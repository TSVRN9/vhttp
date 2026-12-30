//! The call that ended an open connection by one packet, TLS's call right before it: `pump_backlog` hands TLS what waits and then
//! takes the 1-RTT packet it kept (RFC 9001 §5.7), and so does a `receive` that completed the handshake with bytes that waited.
//! `lemma_fed_receive` and `lemma_fed_pump` cut such a call where TLS had answered and the packet was not yet taken: the loss
//! recovery `z` that the entries before the packet's left, from which the packet's first frames were taken, and the server `v`
//! as the refeed found it.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::heard_one::*;
use super::rans::*;
use super::unheard::*;
use crate::api_spec::qs_acts::{got_pkts, is_tls, no_rx};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_heard::log_by;
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::rx_pkts;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_second::{mid_sound, mid_told, sound_here};
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{recs_told, rx_logged};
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
pub open spec fn last_got(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int) -> bool {
    &&& a.len() <= k < b.len() && b[k] is Got
    &&& forall|i: int| a.len() <= i < b.len() && i != k ==> !((#[trigger] b[i]) is Got)
}

/// The call from `o` to `n` cut at its one packet, entry `k` of the log: `v` is the server as the refeed found it, `z` loss recovery
/// after the entries before the packet's, which went on from `m`, where the connection's own calm steps had brought it; and then the
/// packet's first `f` frames.
pub open spec fn fed_cut(o: SpecQuicServer, n: SpecQuicServer, k: int, f: int, m: LdRun, z: LdRun, v: SpecQuicServer, now: u64) -> bool {
    let p = n.log[k]->Got_p;
    let e = o.h3s.conn.ld;
    &&& 0 <= f <= p.frames.len()
    &&& calm(e, m) && quic::api_spec::ld_late::lossless(m, e.steps.len() as int)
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

/// An entry that both logs have.
proof fn lemma_same_at(a: Seq<TlsCall>, b: Seq<TlsCall>, i: int)
    requires
        log_ext(a, b),
        0 <= i < a.len(),
    ensures
        a.len() <= b.len(),
        b[i] == a[i],
{
    reveal(log_ext);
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
        res.0.log == old.log,
        res.0.h3s.conn.now == clamped(now, old.h3s.conn.now),
        calm(old.h3s.conn.ld, res.0.h3s.conn.ld),
        quic::api_spec::ld_late::lossless(res.0.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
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
    let t = clamped(now, old.h3s.conn.now);
    let (v1, v2, v3) = lemma_pump_parts(old, now, r, new, ev, prog);
    assert(pump_feed(v1, v2, now, r) && pump_refeed(v2, v3, now, r) && qs_ensures_settle(v3, new, Seq::empty(), ev) && mid_told(v2)
        && v1.log == old.log) by {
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
    // the steps
    lemma_pump_cut(v1, v2, v3, new, now, r, ev);
    let m = v1.h3s.conn;
    assert(log_cut(m.ld, new.h3s.conn.ld, new.log, old.log.len(), t)) by {
        reveal(cut);
    }
    assert forall|v: int| k < v < new.log.len() implies !((#[trigger] new.log[v]) is Got) by {}
    let (mut f, mut z) = lemma_cut_before(m.ld, new.h3s.conn.ld, new.log, old.log.len(), k, t);
    if new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) {
        lemma_pump_app(old, now, r, new, ev, v1, v2, v3, d, p, s2b, s3);
        z = lemma_all_before(m.ld, new.h3s.conn.ld, new.log, old.log.len(), k, t);
        f = new.log[k]->Got_p.frames.len() as int;
    }
    (f, m.ld, z, v2)
}


/// A packet entered past the first log is one more of the second's.
proof fn lemma_got_more(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int)
    requires
        log_ext(a, b),
        a.len() <= k < b.len(),
        b[k] is Got,
    ensures
        got_pkts(b).len() > got_pkts(a).len(),
    decreases b.len(),
{
    reveal(log_ext);
    let c = b.drop_last();
    assert(b.last() == b[b.len() - 1]);
    assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
    if k < c.len() {
        assert(c[k] == b[k]);
        lemma_got_more(a, c, k);
    } else {
        lemma_pkts_on(a, c);
    }
}

proof fn lemma_pkts_on(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_pkts(b).len() >= got_pkts(a).len(),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
        lemma_pkts_on(a, c);
    }
}

/// RFC 9001 §6.6: past the integrity limit no packet is opened, so none is entered.
#[verifier::spinoff_prover]
proof fn lemma_over_takes_none(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        rx_over(a.kp, a.failed_lh),
    ensures
        got_pkts(b.log) == got_pkts(a.log),
{
    reveal(h3s_step_refeed_kp);
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let rx = rx_of_kp(o, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
    assert(rx.packets.len() == 0);
    if n != o {
        let len = quic::api_spec::pipe_step::again_len(o, path, d);
        let took = super::logrx::lemma_rx_took(o, n, path, len, rx.packets, rx.error, now, rand);
        lemma_unfold_v_dgram_in(n, o, rx.packets, took, rx.error);
        assert(took.len() == 0);
        assert(n.rx_log =~= o.rx_log);
    }
    assert(recs_told(a, b)) by {
        reveal(rx_logged);
    }
    reveal(recs_told);
    assert(rx_pkts(n) =~= rx_pkts(o));
}

/// An entry that a datagram's pass made is a packet's.
proof fn lemma_rx_unfed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, i: int)
    requires
        rx_logged(a, b, d),
        a.log.len() <= i < b.log.len(),
    ensures
        !(b.log[i] is Fed),
{
    reveal(rx_logged);
    reveal(crate::api_spec::qs_taken::rx_ext);
    assert(crate::api_spec::qs_taken::rx_from(b.log[i], d));
}

/// The 1-RTT feed after the refeed.
proof fn lemma_refed_log(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(a, b, tls::flight::Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        log_by(a.log, b.log, None, r.tls),
        log_ext(a.log, b.log),
{
    assert(log_by(a.log, b.log, None, r.tls)) by {
        reveal(qs_ensures_feed);
    }
    assert(log_ext(a.log, b.log)) by {
        reveal(log_by);
    }
}

/// What `receive`'s passes entered, and where they left the server.
#[verifier::spinoff_prover]
proof fn lemma_recv_parts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        log_by(s1.log, s2.log, None, r.tls),
        log_ext(old.log, s1.log),
        log_ext(s1.log, s2.log),
        log_ext(s2.log, s2b.log),
        log_ext(s2b.log, s3.log),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> {
            &&& mid_sound(s2)
            &&& rx_logged(s2, s2b, d)
            &&& log_by(s2b.log, s3.log, None, r.tls)
            &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        },
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)) ==> s2b == s2 && s3 == s2,
        new.log == s3.log,
        new.h3s.conn.hs.peer_tp == s3.h3s.conn.hs.peer_tp,
{
    lemma_settled(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, ev);
    lemma_logged_len(old, s1, d);
    assert(log_by(s1.log, s2.log, None, r.tls));
    assert(log_ext(s1.log, s2.log)) by {
        reveal(log_by);
    }
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_logged_len(s2, s2b, d);
        lemma_refed_log(s2b, s3, now, r, feed_max(d));
    } else {
        crate::api_spec::qs_held::lemma_ext_refl(s2.log);
    }
}

/// The same of a `receive` that handed TLS bytes that waited, completed by them, and then took the packet.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int, i: int)
    -> (res: (int, LdRun, LdRun, SpecQuicServer))
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        last_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
        old.log.len() <= i < k && new.log[i] is Fed,
    ensures
        fed_cut(old, new, k, res.0, res.1, res.2, res.3, clamped(now, old.h3s.conn.now)),
        new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) ==> res.0
            == new.log[k]->Got_p.frames.len(),
{
    hide(receive_mid_kp);
    let t = clamped(now, old.h3s.conn.now);
    let (s1, s2, s2b, s3, s3c) = crate::cids::lemma_receive_ids(old, d, path, now, r, new, ev);
    lemma_recv_parts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let again = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_ext_trans(s2.log, s2b.log, s3.log);
    lemma_ext_trans(s1.log, s2.log, s3.log);
    lemma_ext_trans(old.log, s1.log, s2.log);
    lemma_prefix(old.log, s2.log);
    if k < s1.log.len() {
        lemma_same_at(s1.log, new.log, k);
        lemma_same_at(s1.log, new.log, i);
        lemma_rx_unfed(old, s1, d, i);
    }
    lemma_prefix(s2.log, new.log);
    if k < s2.log.len() {
        lemma_no_got(s1.log, s2.log, r.tls, k);
    }
    assert(again);
    if k >= s2b.log.len() {
        lemma_no_got(s2b.log, s3.log, r.tls, k);
    }
    lemma_prefix(s2b.log, new.log);
    assert(s2b.log[k] == new.log[k]);
    assert(s2.h3s.conn.v_phase_spec() is Open) by {
        reveal(rx_logged);
    }
    if rx_over(s2.kp, s2.failed_lh) {
        lemma_over_takes_none(s2, s2b, d, path, now, r.refeed);
        lemma_got_more(s2.log, s2b.log, k);
    }
    assert(mid_sound(s2));
    assert(sound_here(s2)) by {
        reveal(mid_sound);
    }
    lemma_refed_on(s2, s2b, d, path, now, r.refeed);
    assert(tp_told(s2.h3s.conn, s2.tls) && quic::api::conn::conn_inv(s2.h3s.conn) && crate::api_spec::qs_tls::ran_ok(s2.log, s2.tls)) by {
        reveal(sound_here);
    }
    assert(crate::api_spec::qs_tls::params_ok(s2.log, s2.tls)) by {
        reveal(crate::api_spec::qs_tls::ran_ok);
    }
    assert(s2.h3s.conn.hs.peer_tp is Some);
    // the client's parameters are as the refeed found them
    let ks = qs_rand_cids(r);
    assert(new.tls.tp == old.tls.tp);
    crate::cids::lemma_issues_of(s2b, SpecQuicServer { tls: s2b.tls, ..new }, ks, ks);
    // the steps
    assert(crate::shut::call_at(old, new, now));
    lemma_call_led(old, new, now);
    lemma_cut_receive(old, d, path, now, r, new, ev);
    let e = old.h3s.conn.ld;
    assert(calm(e, e) && quic::api_spec::ld_late::lossless(e, e.steps.len() as int)) by {
        lemma_calm_refl(e);
        quic::api_spec::ld_late::lemma_lossless_none(e, e.steps.len() as int);
    }
    assert(log_cut(e, new.h3s.conn.ld, new.log, old.log.len(), t)) by {
        reveal(cut);
    }
    assert forall|v: int| k < v < new.log.len() implies !((#[trigger] new.log[v]) is Got) by {}
    let (mut f, mut z) = lemma_cut_before(e, new.h3s.conn.ld, new.log, old.log.len(), k, t);
    if new.h3s.conn.v_phase_spec() is Closing && (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) {
        lemma_app_ran(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        z = lemma_all_before(e, new.h3s.conn.ld, new.log, old.log.len(), k, t);
        f = new.log[k]->Got_p.frames.len() as int;
    }
    assert(old.log.len() <= s2.log.len() <= k && s2.log == new.log.take(s2.log.len() as int));
    assert(new.h3s.conn.hs.peer_tp == s2.h3s.conn.hs.peer_tp);
    assert(conn_ld_ok(new.h3s.conn));
    assert(log_ran(e, z, new.log.take(k), old.log.len(), t));
    assert(tp_told(s2.h3s.conn, s2.tls) && crate::api_spec::qs_tls::params_ok(s2.log, s2.tls));
    assert(s2.h3s.conn.v_phase_spec() is Open && s2.h3s.conn.v_live(PacketKind::OneRtt));
    (f, e, z, s2)
}

/// An application's close after `receive`: the passes had left the connection open.
#[verifier::spinoff_prover]
proof fn lemma_app_ran(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
    ensures
        log_ran(old.h3s.conn.ld, new.h3s.conn.ld, new.log, old.log.len(), clamped(now, old.h3s.conn.now)),
{
    lemma_app_open(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_ran_rx(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    reveal(ran);
}

} // verus!
