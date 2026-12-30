//! `gone_tls`'s other case: TLS failed in a call that took one packet, no 1-RTT one, of a connection that was there. The ACK it may carry
//! is one the server's round trip has taken: every frame of the packet ran before TLS was read (quictls `lemma_full_receive`), and
//! gone_took.rs says what they left.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{lemma_first_homed, lemma_slot_lone, lemma_unit_rec};
use crate::gone_kept::*;
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::decided::{agrees, all_judged};
use crate::late::given_too;
use crate::recs::{flights, tied};
use crate::exact::log_acts;
use crate::fated::tp_is;
use crate::heard::*;
use crate::heard_step::{act_of, rx_stepped};
use crate::home::*;
use crate::home_ack::{apart_all, one_addr};
use crate::home_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::is_rec;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::{homed, led_from};
use quic::api_spec::ld_run::{clamped, LdRun};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{fold_ok, ran_ok, tls_fold};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quic::api_spec::ld_run::sents;
use quictls::api_spec::qs_acts::acts_ok;

verus! {

/// The one packet, `a[j]`, TLS failed on or before, of the last datagram opened or not, that may have had a frame the round trip or our
/// connection IDs could be read off (`gone_tls::mild`): all else of its datagram, and all opened after it, had none. An earlier datagram
/// was opened before it. A 1-RTT one was taken when the handshake had been complete before the turn: so it was not one kept from before
/// (`held_back`), which the pump takes under other steps.
#[verifier::opaque]
pub open spec fn lone_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    exists|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| 0 <= i < a.len() && i != j && (#[trigger] a[i]) is Opened
            && (j < i || a[i]->Opened_at == a[j]->Opened_at) ==> crate::gone_tls::mild(a[i]))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]))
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

/// Unit `u`, a datagram, that ended the connection for TLS: the round trip it left is that of the acts `q` before it, those of the
/// call's packets `xs`, and the recovery acts its ACK frames made, however many there were.
#[verifier::spinoff_prover]
pub proof fn lemma_lone_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, xs: Seq<Act>, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64,
    rnd: SpecRand, new: SpecServer, x: Addr, at: int, rd: int, cnt: nat)
    requires
        lone_before(h, cfg, l, q, old.slots[c], now, x),
        delivered(old, c, d, from, now, rnd, new),
        from == x,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        tls_fold(cfg.chains, l.tp, new.slots[c].q.log).2 is Some,
        quic::conn::conn_ld_ok(new.slots[c].q.h3s.conn),
        all_judged(h, q),
        tls_rand(h, rd) == rnd.tls,
        xs == log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, rd, cnt),
        homebody(h, xs, x),
    ensures
        ({
            let (o, z) = (old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].q.h3s.conn.ld);
            &&& 0 <= o <= z.steps.len() && led_from(z, o)
            &&& z.now_state().v.rtt[0] == rtt(h, cfg, l, woven(z, old.slots[c].addrs, false, o, q, xs), x)
        }),
{
    reveal(lone_before);
    let (s, n) = (old.slots[c], new.slots[c]);
    let ev = lemma_lone_path(h, cfg, l, q, old, c, d, from, now, rnd, new, x);
    lemma_lone_failed(cfg.chains, l.tp, s.q, n.q);
    lemma_lone_homed(h, cfg, l, q, s, n, d, rnd, ev, now, x);
    lemma_lone_call(h, cfg, l, q, xs, s, n, d, rnd, ev, now, x, at, rd, cnt);
}

/// The history and the log of that call.
#[verifier::spinoff_prover]
proof fn lemma_lone_call(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, xs: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, x: Addr, at: int, rd: int, cnt: nat)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        quictls::qsg::cuts::failed_in(cfg.chains, l.tp, s.q, n.q),
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        homed(n.q.h3s.conn.ld, 0),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        all_judged(h, q),
        tls_rand(h, rd) == rnd.tls,
        xs == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        homebody(h, xs, x),
    ensures
        ({
            let (o, z) = (s.q.h3s.conn.ld.steps.len() as int, n.q.h3s.conn.ld);
            &&& 0 <= o <= z.steps.len() && led_from(z, o)
            &&& z.now_state().v.rtt[0] == rtt(h, cfg, l, woven(z, s.addrs, false, o, q, xs), x)
        }),
{
    lemma_lone_old(h, cfg, l, q, s, now, x);
    lemma_lone_entries(h, cfg, xs, s, n, d, rnd, ev, now, x, at, rd, cnt, l);
    lemma_lone_sync(h, cfg, l, q, xs, s, n, now, x, at, rd, cnt);
}

#[verifier::spinoff_prover]
proof fn lemma_lone_sync(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, xs: Seq<Act>, s: SpecSlot, n: SpecSlot, now: u64, x: Addr, at: int,
    rd: int, cnt: nat)
    requires
        old_facts(h, cfg, l, q, s, now, x),
        call_facts(h, cfg, l, s, n, now, rd),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        xs == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        homebody(h, xs, x),
    ensures
        ({
            let (o, z) = (s.q.h3s.conn.ld.steps.len() as int, n.q.h3s.conn.ld);
            &&& 0 <= o <= z.steps.len() && led_from(z, o)
            &&& z.now_state().v.rtt[0] == rtt(h, cfg, l, woven(z, s.addrs, false, o, q, xs), x)
        }),
{
    let (e, z, log) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.q.log);
    reveal(old_facts);
    reveal(call_facts);
    assert(e.steps.len() <= z.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(flights(h, xs).len() == 0) by {
        crate::gone_kept::lemma_log_unsent(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt);
        crate::gone_ended::lemma_no_flights(h, xs);
    }
    crate::gone_ended::lemma_ended_sync(h, cfg, l, s, q, xs, log, z, n.q.tls, now, x, at, rd, cnt);
}

/// TLS after the call is what its log says.
#[verifier::spinoff_prover]
proof fn lemma_lone_ran_ok(a: SpecQuicServer, d: Seq<u8>, now: u64, rnd: SpecRand, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(a, d, 0, now, rnd, b, ev),
    ensures
        rx_stepped(a, b, Some(d), rnd.tls),
{
    crate::heard_step::lemma_receive_rx(a, d, 0, now, rnd, b, ev);
}

/// What the slot before the call says of the acts before it.
#[verifier::opaque]
pub(crate) open spec fn old_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, now: u64, x: Addr) -> bool {
    let e = s.q.h3s.conn.ld;
    &&& home_slot(h, cfg, l, s, q, now, x)
    &&& sents(e.steps).len() == flights(h, q).len()
    &&& agrees(q, e, e.steps.len() as int)
    &&& tied(sents(e.steps), flights(h, q), s.addrs)
    &&& apart_all(pkts(h, q))
    &&& homebody(h, q, x)
    &&& given_too(h, cfg, l, q, e.now_state())
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_old(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
    ensures
        old_facts(h, cfg, l, q, s, now, x),
{
    reveal(old_facts);
    lemma_counts_told(h, cfg, l, q, s, now, x);
    reveal(counts_seen);
    let e = s.q.h3s.conn.ld;
    assert(agrees(q, e, e.steps.len() as int) && tied(sents(e.steps), flights(h, q), s.addrs) && apart_all(pkts(h, q)) && homebody(h, q, x)) by {
        reveal(crate::home_pto::seen_all);
        reveal(crate::home_ack::stands);
    }
    assert(sents(e.steps).len() == flights(h, q).len()) by {
        reveal(tied);
    }
    assert(given_too(h, cfg, l, q, e.now_state())) by {
        reveal(crate::home_pto::seen_all);
    }
}

/// ... and what the call says of its log and history.
#[verifier::opaque]
pub closed spec fn call_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, now: u64, rd: int) -> bool {
    let (e, z, log) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.q.log);
    let n0 = s.q.log.len() as int;
    &&& log_ran(e, z, log, s.q.log.len(), clamped(now, s.q.h3s.conn.now))
    &&& s.q.log.len() <= log.len() && log.take(n0) == s.q.log
    &&& forall|k: int| n0 <= k < log.len() && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(h, rd)
    &&& z.grew(e) && led_from(z, e.steps.len() as int) && sents(z.steps) == sents(e.steps)
    &&& quic::api_spec::ld_run::ld_ok(z) && homed(z, 0)
    &&& acts_ok(cfg.chains, l.tp, log) && ran_ok(log, n.q.tls) && n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp
}

#[verifier::spinoff_prover]
proof fn lemma_lone_entries(h: Seq<Ev>, cfg: SpecConfig, xs: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, x: Addr, at: int, rd: int, cnt: nat, l: Life)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now,
        quictls::qsg::cuts::failed_in(cfg.chains, l.tp, s.q, n.q),
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls_rand(h, rd) == rnd.tls,
        xs == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        homebody(h, xs, x),
        homed(n.q.h3s.conn.ld, 0),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
    ensures
        call_facts(h, cfg, l, s, n, now, rd),
{
    reveal(call_facts);
    assert(quic::api_spec::ld_run::ld_ok(n.q.h3s.conn.ld)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    lemma_lone_ran_ok(s.q, d, now, rnd, n.q, ev);
    let (e, z, log) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.q.log);
    let n0 = s.q.log.len() as int;
    crate::heard_step::lemma_receive_rx(s.q, d, 0, now, rnd, n.q, ev);
    quictls::qsg::cuts::lemma_full_receive(s.q, d, 0, now, rnd, n.q, ev, cfg.chains, l.tp);
    assert(clamped(now, s.q.h3s.conn.now) == now);
    assert(log_ran(e, z, log, s.q.log.len(), now) && log.take(n0) == s.q.log && n0 <= log.len()) by {
        reveal(quictls::api_spec::qs_held::log_ext);
        assert(log.take(n0) =~= s.q.log);
    }
    assert forall|k: int| n0 <= k < log.len() && (#[trigger] log[k]) is Fed implies log[k]->Fed_rand == tls_rand(h, rd) by {
        reveal(quictls::api_spec::qs_heard::log_by);
        assert(quictls::api_spec::qs_heard::heard(log[k], s.q.log.len(), Some(d), rnd.tls));
    }
    assert forall|k: int| n0 <= k < log.len() && (#[trigger] log[k]) is Got implies no_reply(log[k]->Got_p.frames) by {
        crate::home_run::lemma_heard_home(h, log, n0, at, rd, cnt, x, k);
    }
    crate::gone_ended::lemma_ran_led(e, z, log, s.q.log.len(), now);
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
