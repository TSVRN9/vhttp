//! `gone_tls`'s other case: TLS failed in a call that took one packet, no 1-RTT one, of a connection that was there. The ACK it may carry
//! is one the server's round trip has taken: every frame of the packet ran before TLS was read (quictls `lemma_full_receive`), and
//! gone_took.rs says what they left.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{lemma_first_homed, lemma_first_tp, lemma_slot_lone, lemma_slot_log, lemma_unit_rec};
use crate::gone_kept::*;
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::gone_took::{left_by, lemma_left};
use crate::fated::tp_is;
use crate::heard::*;
use crate::heard_step::{act_of, rx_stepped};
use crate::home::*;
use crate::home_ack::one_addr;
use crate::home_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::is_rec;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{clamped, LdRun};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_ran::ack_tp_in;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{fold_ok, ran_ok, tls_fold};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;

verus! {

/// The packet TLS failed on or before, `a[j]`, is the first opened of its datagram, after an earlier datagram, and nothing opened after it
/// had a frame that the round trip or our connection IDs could be read off (`gone_tls::mild`).
pub open spec fn lone_last(h: Seq<Ev>, a: Seq<Act>, e: int) -> bool {
    exists|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> crate::gone_tls::mild(#[trigger] a[i]))
        && (forall|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened ==> a[i]->Opened_at != a[j]->Opened_at)
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened) && !(a[j]->Opened_p.kind is OneRtt)
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]))
}

/// Entry `k` is the first packet the log took from `n` on, and those after it have mild frames.
#[verifier::opaque]
pub open spec fn only_got(log: Seq<TlsCall>, n: int, k: int) -> bool {
    &&& n <= k < log.len() && log[k] is Got
    &&& forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got)
    &&& forall|i: int| k < i < log.len() && (#[trigger] log[i]) is Got ==> crate::gone_tls::mild_frames(log[i]->Got_p.frames)
}

/// TLS and loss recovery of the slot `s`, open, as the acts `f` of its life give them.
#[verifier::opaque]
pub open spec fn lone_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, now: u64, x: Addr) -> bool {
    &&& ran_ok(s.q.log, s.q.tls)
    &&& s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp
    &&& tls(h, cfg, l, f) == tls_fold(cfg.chains, l.tp, s.q.log)
    &&& tls_fold(cfg.chains, l.tp, s.q.log).2 is None
    &&& counts_seen(h, cfg, l, f, s, now, x)
    &&& s.q.h3s.conn.rs is Some && s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now
}

/// The call of a datagram in which TLS failed, and whose first packet is entry `k`: loss recovery ran its frames.
proof fn lemma_lone_ran(cs: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand,
    n: SpecQuicServer, ev: Seq<AppEvent>, k: int)
    requires
        receive_step(o, d, path, now, rnd, n, ev),
        o.h3s.conn.v_phase_spec() is Open,
        quictls::qsg::cuts::failed_in(cs, tp, o, n),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        only_got(n.log, o.log.len() as int, k),
        n.log[k]->Got_seen <= k,
    ensures
        ld_frames(o.h3s.conn.ld, n.h3s.conn.ld, of_kind(n.log[k]->Got_p.kind, n.log[k]->Got_p.frames), clamped(now, o.h3s.conn.now),
            ack_tp_in(n.log.take(n.log[k]->Got_seen as int))),
{
    quictls::qsg::cuts::lemma_full_receive(o, d, path, now, rnd, n, ev, cs, tp);
    reveal(only_got);
    assert forall|v: int| k < v < n.log.len() && (#[trigger] n.log[v]) is Got implies quictls::qsg::born_rtt::rtt_quiet(n.log[v]->Got_p.frames) by {
        let fs = n.log[v]->Got_p.frames;
        assert(crate::gone_tls::mild_frames(fs));
        assert forall|f: int| 0 <= f < fs.len() implies !((#[trigger] fs[f]) is Ack) && !(fs[f] is PathResponse) by {}
    }
    quictls::qsg::heard_one::lemma_ran_first(o.h3s.conn.ld, n.h3s.conn.ld, n.log, o.log.len(), k, clamped(now, o.h3s.conn.now));
}

/// What such a packet left of the round trip: all of its frames' samples.
#[verifier::spinoff_prover]
proof fn lemma_lone_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, now: u64, x: Addr, tp: quic::api::recovery::AckTp)
    requires
        y is Opened && home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.v_phase_spec() is Open,
        ld_frames(s.q.h3s.conn.ld, n.q.h3s.conn.ld, of_kind(y->Opened_p.kind, y->Opened_p.frames), now, tp),
        tp_is(h, cfg, l, q, tp),
        homed(n.q.h3s.conn.ld, 0),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
    ensures
        n.q.h3s.conn.ld.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, y, y->Opened_p.frames.len() as int, x),
{
    let (e, z) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let f = y->Opened_p.frames.len() as int;
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(crate::home_pto::seen_all(h, cfg, l, q, e, s.addrs, x) && sync(h, cfg, l, q, e.now_state(), 0, x)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert(time_of(h, q) == now) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert(quic::api_spec::ld_run::ld_ok(z)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    assert(y->Opened_p.frames.take(f) =~= y->Opened_p.frames);
    lemma_left(h, cfg, l, q, y, f, e, z, s.addrs, x, now, tp);
    assert(cut_to(y, f) == y) by {
        assert(cut_to(y, f)->Opened_p.frames =~= y->Opened_p.frames);
    }
    reveal(left_by);
}

/// Unit `u`, a datagram, that ended the connection for TLS and entered the one packet `y`: the round trip it left is what the acts `q`
/// before it and that packet give.
#[verifier::spinoff_prover]
pub proof fn lemma_lone_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64,
    rnd: SpecRand, new: SpecServer, x: Addr, k: int)
    requires
        lone_before(h, cfg, l, q, old.slots[c], now, x),
        delivered(old, c, d, from, now, rnd, new),
        from == x,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        tls_fold(cfg.chains, l.tp, new.slots[c].q.log).2 is Some,
        only_got(new.slots[c].q.log, old.slots[c].q.log.len() as int, k),
        !(new.slots[c].q.log[k]->Got_p.kind is OneRtt),
        y is Opened && y->Opened_p == new.slots[c].q.log[k]->Got_p,
        home_act(h, y, x),
        quic::conn::conn_ld_ok(new.slots[c].q.h3s.conn),
    ensures
        new.slots[c].q.h3s.conn.ld.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, y, y->Opened_p.frames.len() as int, x),
{
    reveal(only_got);
    reveal(lone_before);
    let (s, n) = (old.slots[c], new.slots[c]);
    let ev = lemma_lone_path(h, cfg, l, q, old, c, d, from, now, rnd, new, x);
    lemma_lone_failed(cfg.chains, l.tp, s.q, n.q);
    lemma_lone_taken(h, cfg, l, q, y, s, n, d, rnd, ev, now, x, k);
}

proof fn lemma_lone_failed(cs: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, o: SpecQuicServer, n: SpecQuicServer)
    requires
        ran_ok(o.log, o.tls),
        o.tls.cfg == cs && o.tls.tp == tp,
        tls_fold(cs, tp, o.log).2 is None,
        tls_fold(cs, tp, n.log).2 is Some,
    ensures
        quictls::qsg::cuts::failed_in(cs, tp, o, n),
{
    assert(fold_ok(o.log, o.tls)) by {
        reveal(ran_ok);
    }
    reveal(quictls::qsg::cuts::failed_in);
}

/// The datagram came on the connection's one path.
proof fn lemma_lone_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64,
    rnd: SpecRand, new: SpecServer, x: Addr) -> (ev: Seq<AppEvent>)
    requires
        delivered(old, c, d, from, now, rnd, new),
        from == x,
        counts_seen(h, cfg, l, q, old.slots[c], now, x),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        receive_step(old.slots[c].q, d, 0, now, rnd, new.slots[c].q, ev),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    assert(path == 0) by {
        reveal(counts_seen);
        reveal(home_slot);
        assert(one_addr(s.addrs, 0, x));
        assert(s.addrs.contains_key(0));
    }
    ev
}

/// And the slot took it.
#[verifier::spinoff_prover]
proof fn lemma_lone_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, x: Addr, k: int)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        quictls::qsg::cuts::failed_in(cfg.chains, l.tp, s.q, n.q),
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= k < n.q.log.len() && n.q.log[k] is Got,
        only_got(n.q.log, s.q.log.len() as int, k),
        !(n.q.log[k]->Got_p.kind is OneRtt),
        y is Opened && y->Opened_p == n.q.log[k]->Got_p,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.rs is Some,
        quic::conn::conn_ld_ok(n.q.h3s.conn),
    ensures
        n.q.h3s.conn.ld.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, y, y->Opened_p.frames.len() as int, x),
{
    let tp = lemma_lone_read(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, k);
    lemma_lone_homed(h, cfg, l, q, s, n, d, rnd, ev, now, x);
    lemma_lone_left(h, cfg, l, q, y, s, n, now, x, tp);
}

/// What the call did of the packet, and by which transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_lone_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, k: int) -> (tp: quic::api::recovery::AckTp)
    requires
        receive_step(o, d, 0, now, rnd, n, ev),
        o.h3s.conn.v_phase_spec() is Open,
        o.h3s.conn.now <= now,
        quictls::qsg::cuts::failed_in(cfg.chains, l.tp, o, n),
        o.tls.cfg == cfg.chains && o.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, o.log),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        only_got(n.log, o.log.len() as int, k),
        !(n.log[k]->Got_p.kind is OneRtt),
    ensures
        tp_is(h, cfg, l, q, tp),
        ld_frames(o.h3s.conn.ld, n.h3s.conn.ld, of_kind(n.log[k]->Got_p.kind, n.log[k]->Got_p.frames), now, tp),
{
    let tp = lemma_lone_log(h, cfg, l, q, o, n, d, rnd, ev, now, k);
    assert(clamped(now, o.h3s.conn.now) == now);
    lemma_lone_ran(cfg.chains, l.tp, o, d, 0, now, rnd, n, ev, k);
    tp
}

/// The client's transport parameters for the packet are what the acts before the call say.
#[verifier::spinoff_prover]
proof fn lemma_lone_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, k: int) -> (tp: quic::api::recovery::AckTp)
    requires
        receive_step(o, d, 0, now, rnd, n, ev),
        o.tls.cfg == cfg.chains && o.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, o.log),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        !(n.log[k]->Got_p.kind is OneRtt),
    ensures
        n.log[k]->Got_seen <= k,
        tp == ack_tp_in(n.log.take(n.log[k]->Got_seen as int)),
        tp_is(h, cfg, l, q, tp),
{
    hide(tp_is);
    lemma_lone_order(o, d, now, rnd, n, ev, k);
    lemma_slot_log(h, cfg, l, q, o, n, d, rnd, ev, now, k);
    ack_tp_in(n.log.take(n.log[k]->Got_seen as int))
}

/// Loss recovery goes on on the one path.
#[verifier::spinoff_prover]
proof fn lemma_lone_homed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, x: Addr)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.rs is Some,
    ensures
        homed(n.q.h3s.conn.ld, 0),
{
    lemma_slot_lone(h, cfg, l, q, s, now, x);
    lemma_first_homed(s.q, n.q, d, rnd, ev, now);
}

/// No packet but a 1-RTT one is entered after TLS was fed.
proof fn lemma_lone_order(o: SpecQuicServer, d: Seq<u8>, now: u64, rnd: SpecRand, n: SpecQuicServer, ev: Seq<AppEvent>, k: int)
    requires
        receive_step(o, d, 0, now, rnd, n, ev),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        !(n.log[k]->Got_p.kind is OneRtt),
    ensures
        forall|i: int| o.log.len() <= i < k ==> !((#[trigger] n.log[i]) is Fed),
{
    quictls::qsg::cuts::lemma_receive_behind(o, d, 0, now, rnd, n, ev);
}

// =====================================================================================================================
// Where an entry's act stands
// =====================================================================================================================

/// A kept entry's act stands where the acts of the entries before it end.
pub proof fn lemma_log_pos(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, i: int)
    requires
        0 <= n <= i < k <= log.len(),
        kept(log[i]),
    ensures
        log_acts(log, n, i, at, r, m).len() < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[log_acts(log, n, i, at, r, m).len() as int] == act_of(log[i], at, r, seen_acts(log, n, log[i], m)),
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    let ys = log_acts(log, n, k, at, r, m);
    assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
    assert(!kept(log[k - 1]) ==> ys == xs);
    if i < k - 1 {
        lemma_log_pos(log, n, k - 1, at, r, m, i);
        let v = log_acts(log, n, i, at, r, m).len() as int;
        assert(ys[v] == xs[v]);
    }
}

/// No kept entry, no act.
pub proof fn lemma_log_none(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
        forall|i: int| n <= i < k ==> !kept(#[trigger] log[i]),
    ensures
        log_acts(log, n, k, at, r, m).len() == 0,
    decreases k,
{
    if !(k <= n || k <= 0) {
        assert(!kept(log[k - 1]));
        lemma_log_none(log, n, k - 1, at, r, m);
    }
}

/// An opened act of a log is of one of its packets.
pub proof fn lemma_log_got(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, v: int) -> (i: int)
    requires
        0 <= n && k <= log.len(),
        0 <= v < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[v] is Opened,
    ensures
        n <= i < k && log[i] is Got,
        v == log_acts(log, n, i, at, r, m).len(),
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    let ys = log_acts(log, n, k, at, r, m);
    assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
    assert(!kept(log[k - 1]) ==> ys == xs);
    if v < xs.len() {
        assert(ys[v] == xs[v]);
        lemma_log_got(log, n, k - 1, at, r, m, v)
    } else {
        assert(ys[v] == act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m)));
        k - 1
    }
}

/// `put_all` of acts none of which is recovery's: each at its place, moved.
pub proof fn lemma_put_at(b: Seq<Act>, xs: Seq<Act>, i: int) -> (q: Seq<Act>)
    requires
        forall|t: int| 0 <= t < xs.len() ==> !is_rec(#[trigger] xs[t]),
        0 <= i < xs.len(),
    ensures
        put_all(b, xs).len() == b.len() + xs.len(),
        put_all(b, xs)[b.len() + i] == moved(q, xs[i]),
    decreases xs.len(),
{
    let d = xs.drop_last();
    let f = put_all(b, d);
    lemma_put_len(b, d);
    assert(!is_rec(xs.last()));
    assert(put_all(b, xs) == f.push(moved(f, xs.last())));
    if i == xs.len() - 1 {
        f
    } else {
        assert forall|t: int| 0 <= t < d.len() implies !is_rec(#[trigger] d[t]) by {
            assert(d[t] == xs[t]);
        }
        let q = lemma_put_at(b, d, i);
        assert(f.push(moved(f, xs.last()))[b.len() + i] == f[b.len() + i]);
        assert(d[i] == xs[i]);
        q
    }
}

pub proof fn lemma_put_len(b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|t: int| 0 <= t < xs.len() ==> !is_rec(#[trigger] xs[t]),
    ensures
        put_all(b, xs).len() == b.len() + xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let d = xs.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies !is_rec(#[trigger] d[t]) by {
            assert(d[t] == xs[t]);
        }
        lemma_put_len(b, d);
        assert(!is_rec(xs.last()));
    }
}

} // verus!
