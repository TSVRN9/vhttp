//! The round trip of the acts over a run, while the client stays at one address: at every view, the whole acts of a life whose
//! connection is open have the round trip that the connection's recovery has (`home_slot`). A unit does one of three things to a slot:
//! it hears a datagram (`home_log.rs`), it takes steps that no frame made, or it reads the clock.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::h3_told::is_said;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::priced::*;
use crate::judged_run::{lemma_far, lemma_flights_marks, lemma_flights_put, lemma_judged_add, lemma_judged_put, lemma_judged_weave, starts_at};
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::*;
use crate::theorem::*;
use crate::ruling::*;
use crate::late::*;
use crate::probes::{act_room, lemma_probing_heard, lemma_probing_new, roomed, steps_room};
use crate::home_wait::*;
use crate::home_near::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// One life
// =====================================================================================================================

/// Recovery's own acts are at home anywhere.
pub proof fn lemma_home_strip(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        homebody(h, a, x) ==> homebody(h, strip(a), x),
        homebody(h, strip(a), x) && (forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Path)) ==> homebody(h, a, x),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(strip(a) =~= a);
    } else {
        let (b, y) = (a.drop_last(), a.last());
        lemma_home_strip(h, b, x);
        assert(forall|i: int| 0 <= i < b.len() ==> b[i] == a[i]);
        assert(y == a[a.len() - 1]);
        assert(b.push(y) =~= a);
        lemma_home_push(h, b, y, x);
        lemma_home_push(h, strip(b), blank(y), x);
    }
}

/// The entries of a log reset no path if none is a PATH_RESPONSE.
pub proof fn lemma_ran_unreset(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
    ensures
        n.grew(o),
        unreset(o) ==> unreset(n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_unreset(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        assert forall|k: int| i <= k < b.drop_last().len() && (#[trigger] b.drop_last()[k]) is Got implies no_reply(b.drop_last()[k]->Got_p.frames) by {
            assert(b.drop_last()[k] == b[k]);
        }
        lemma_ran_unreset(o, m, b.drop_last(), i, now);
        let e = b[b.len() - 1];
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]).1 is PathResponse) by {
                assert(!(p.frames[v] is PathResponse));
            }
            lemma_frames_led(m, n, xs, now, ack_tp_in(b.drop_last().take(e->Got_seen as int)));
            if unreset(m) {
                lemma_unreset_on(m, n);
            }
        } else {
            lemma_idle_unreset(m, n);
        }
        lemma_grew_trans(o, m, n);
    }
}

proof fn lemma_idle_unreset(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        unreset(o) ==> unreset(n),
{
    lemma_idle_grew(o, n);
    if unreset(o) {
        assert forall|i: int| o.steps.len() <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Reset) by {
            reveal(ld_idle);
            assert(no_frames(n.steps[i].act));
        }
        lemma_unreset_on(o, n);
    }
}

/// No frame made the steps from `i` on, and none started an estimator.
#[verifier::opaque]
pub open spec fn hushed(r: LdRun, i: int) -> bool {
    forall|v: int| i <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        && !(r.steps[v].act is Acked)
}

/// What a slot whose connection is open has in its life's acts `a` at time `t`, its client at `x`: one path, and its round trip.
#[verifier::opaque]
pub open spec fn home_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, t: u64, x: Addr) -> bool {
    let c = s.q.h3s.conn;
    &&& lone(s.q, 0)
    &&& one_addr(s.addrs, 0, x)
    &&& unreset(c.ld)
    &&& sync(h, cfg, l, a, c.ld.now_state(), 0, x)
    &&& probes_waited(h, cfg, l, a, c.ld.now_state())
    &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
    &&& time_of(h, a) == t
}

// ---- heard ---------------------------------------------------------------------------------------------------------------

pub proof fn lemma_slot_zero()
    ensures
        path_slot(0) == 0,
{
}

proof fn lemma_rx_slot(g: Rx, s: SpecSlot)
    requires
        g.rx_runs(),
        g.begun(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
        g.p == 0,
        g.r == s.q.h3s.conn.ld,
        g.addrs == s.addrs,
        lone(s.q, 0),
        probes_waited(g.h, g.cfg, g.l, woven(g.r, g.addrs, false, g.o, g.b, g.all()), g.r.now_state()),
    ensures
        home_slot(g.h, g.cfg, g.l, s, woven(g.r, g.addrs, false, g.o, g.b, g.all()), g.time(), g.x),
        stop(g.r, false, g.o, g.all(), g.all().len() as int) == g.r.steps.len(),
{
    lemma_unit_level(g);
    lemma_slot_zero();
    assert(one_addr(g.addrs, 0, g.x) && unreset(g.r)) by {
        reveal(Rx::rx_runs);
    }
    reveal(home_slot);
}

/// The packets heard are the acts'.
pub proof fn lemma_heard_home(h: Seq<Ev>, log: Seq<TlsCall>, n: int, at: int, rd: int, m: nat, x: Addr, k: int)
    requires
        homebody(h, log_acts(log, n, log.len() as int, at, rd, m), x),
        0 <= n <= k < log.len(),
        log[k] is Got,
    ensures
        no_reply(log[k]->Got_p.frames),
{
    let all = log_acts(log, n, log.len() as int, at, rd, m);
    lemma_acts_at(log, n, k, at, rd, m, log.len() as int);
    let v = log_acts(log, n, k, at, rd, m).len() as int;
    assert(home_act(h, all[v], x)) by {
        reveal(homebody);
    }
}

proof fn lemma_acts_at(log: Seq<TlsCall>, n: int, k: int, at: int, rd: int, m: nat, j: int)
    requires
        0 <= n <= k < j <= log.len(),
        kept(log[k]),
    ensures
        log_acts(log, n, k, at, rd, m).len() < log_acts(log, n, j, at, rd, m).len(),
        log_acts(log, n, j, at, rd, m)[log_acts(log, n, k, at, rd, m).len() as int] == act_of(log[k], at, rd, seen_acts(log, n, log[k], m)),
    decreases j,
{
    if j > k + 1 {
        lemma_acts_at(log, n, k, at, rd, m, j - 1);
    }
}

/// What TLS answered, at each entry.
proof fn lemma_runs_tls(g: Rx, t: tls::api_spec::SpecTls)
    requires
        ran_ok(g.log, t),
        t.cfg == g.cfg.chains,
        t.tp == g.l.tp,
    ensures
        forall|k: int| 0 <= k <= g.log.len() ==> tls_fold(g.cfg.chains, g.l.tp, #[trigger] g.log.take(k)).1 == answers(g.log.take(k)),
{
    assert forall|k: int| 0 <= k <= g.log.len() implies tls_fold(g.cfg.chains, g.l.tp, #[trigger] g.log.take(k)).1 == answers(g.log.take(k)) by {
        lemma_answered_at(g.log, t, k);
    }
}

/// A slot that was there hears.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, xs: Seq<Act>, t: u64, x: Addr, at: int,
    rd: int, cnt: nat, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        home_slot(h, cfg, l, s, a, t, x),
        n.q.h3s.conn.v_phase_spec() is Open,
        heard_on(s.q, n.q, t),
        lone(n.q, 0),
        one_addr(n.addrs, 0, x),
        s.q.h3s.conn.now <= t && s.q.h3s.conn.ld.now_state().clock <= t,
        starts_at(h, n.q.h3s.conn.ld, false, s.q.h3s.conn.ld.steps.len() as int, a, xs, n.addrs),
        sents(s.q.h3s.conn.ld.steps).len() == flights(h, a).len(),
        apart_all(pkts(h, a)),
        homebody(h, a, x),
        homebody(h, xs, x),
        given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state()),
        unfired(n.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int),
        tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, s.q.log),
        acts_ok(cfg.chains, l.tp, n.q.log),
        ran_ok(n.q.log, n.q.tls),
        n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp,
        log_by(s.q.log, n.q.log, d, rt),
        tls_rand(h, rd) == rt,
        xs == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
    ensures
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, false, s.q.h3s.conn.ld.steps.len() as int, a, xs), t, x),
        stop(n.q.h3s.conn.ld, false, s.q.h3s.conn.ld.steps.len() as int, xs, xs.len() as int) == n.q.h3s.conn.ld.steps.len(),
{
    hide(tls::server::spec_on_crypto);
    let (p, q) = (s.q, n.q);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    let now = clamped(t, p.h3s.conn.now);
    let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, q.log, p.log.len(), now) && lossless(m, e.steps.len() as int);
    let o = e.steps.len() as int;
    let g = Rx { h, cfg, l, r, addrs: n.addrs, p: 0, x, o, b: a, m, log: q.log, n0: p.log.len(), at, rd, cnt, now };
    assert(p.log.len() <= q.log.len() && q.log.take(p.log.len() as int) =~= p.log) by {
        reveal(log_ext);
    }
    assert(unreset(e) && a.len() > 0) by {
        reveal(home_slot);
    }
    lemma_unreset_calm(e, m);
    assert forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_heard_home(h, q.log, p.log.len() as int, at, rd, cnt, x, k);
    }
    lemma_ran_unreset(m, r, q.log, p.log.len(), now);
    assert(m.grew(e)) by {
        reveal(calm);
    }
    lemma_grew_trans(e, m, r);
    lemma_slot_zero();
    lemma_steps_kept(e, m, r);
    assert(g.rx_runs()) by {
        lemma_runs_tls(g, q.tls);
        assert(ld_ok(r)) by {
            reveal(starts_at);
        }
        assert forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Fed implies g.log[k]->Fed_rand == tls_rand(h, rd) by {
            reveal(log_by);
        }
        assert forall|v: int| o <= v < m.steps.len() implies !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Acked) by {
            reveal(calm);
            assert(r.steps[v] == m.steps[v]);
        }
        reveal(Rx::rx_runs);
    }
    assert(g.begun()) by {
        lemma_begun_sents(h, e, r, a, xs, n.addrs);
        assert(r.at(o) == e.now_state()) by {
            reveal(LdRun::grew);
        }
        assert(sync(h, cfg, l, a, e.now_state(), 0, x) && (a[0] is Opened || a[0] is Refused) && time_of(h, a) == t) by {
            reveal(home_slot);
        }
        reveal(Rx::begun);
    }
    assert(g.time() == t) by {
        assert(r.at(o) == e.now_state()) by {
            reveal(LdRun::grew);
        }
    }
    assert(probes_waited(h, cfg, l, a, r.at(o))) by {
        reveal(home_slot);
        reveal(LdRun::grew);
    }
    lemma_log_unsent(q.log, p.log.len() as int, q.log.len() as int, at, rd, cnt);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_probing_heard(h, cfg, l, r, n.addrs, false, o, a, xs);
    lemma_rx_slot(g, n);
}

/// Nothing sent is missing before the unit.
proof fn lemma_begun_sents(h: Seq<Ev>, e: LdRun, r: LdRun, a: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, false, e.steps.len() as int, a, xs, m),
        r.grew(e),
        sents(e.steps).len() == flights(h, a).len(),
    ensures
        all_judged(h, a),
        agrees(a, r, e.steps.len() as int),
        tied(sents(r.steps), flights(h, a), m),
        sents(r.steps.take(e.steps.len() as int)) == sents(r.steps),
{
    reveal(starts_at);
    let n = r.steps.len() as int;
    let o = e.steps.len() as int;
    assert(flights(h, a) + flights(h, xs) =~= flights(h, a));
    assert(sents(r.steps).len() == flights(h, a).len()) by {
        reveal(tied);
    }
    assert(r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    lemma_sents_grow(r.steps, o, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(e.steps) =~= sents(r.steps)) by {
        let c = sents(e.steps);
        assert(c.take(c.len() as int) =~= c);
        assert(sents(r.steps).take(c.len() as int) =~= sents(r.steps));
    }
}

/// A slot made hears its first datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_born_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: SpecSlot, o: LdRun, xs: Seq<Act>, t: u64, x: Addr, at: int, rd: int, d: Seq<u8>,
    rt: Seq<u8>)
    requires
        n.q.h3s.conn.v_phase_spec() is Open,
        o.steps.len() == 0,
        log_ran(o, n.q.h3s.conn.ld, n.q.log, 1, t),
        lone(n.q, 0),
        one_addr(n.addrs, 0, x),
        starts_at(h, n.q.h3s.conn.ld, false, 0, Seq::empty(), xs, n.addrs),
        homebody(h, xs, x),
        acts_ok(cfg.chains, l.tp, n.q.log),
        ran_ok(n.q.log, n.q.tls),
        n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp,
        born_by(n.q.log, d, rt),
        tls_rand(h, rd) == rt,
        ev_now(h[at]) == t,
        xs == log_acts(n.q.log, 1, n.q.log.len() as int, at, rd, 0),
        unfired(n.q.h3s.conn.ld, 0),
    ensures
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, false, 0, Seq::empty(), xs), t, x),
        stop(n.q.h3s.conn.ld, false, 0, xs, xs.len() as int) == n.q.h3s.conn.ld.steps.len(),
{
    hide(tls::server::spec_on_crypto);
    let q = n.q;
    let r = q.h3s.conn.ld;
    let a = Seq::<Act>::empty();
    let g = Rx { h, cfg, l, r, addrs: n.addrs, p: 0, x, o: 0, b: a, m: o, log: q.log, n0: 1, at, rd, cnt: 0, now: t };
    assert(q.log.len() > 1 && q.log[0] is Born && kept(q.log[1]) && !(q.log[1] is Fed) && forall|k: int| 1 <= k < q.log.len() && (
    #[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == rt) by {
        reveal(born_by);
        reveal(log_by);
        reveal(log_ext);
        reveal(quictls::api_spec::qs_taken::first_entry);
        let od = quictls::cids::initial_od(d)->Some_0;
        let b = seq![TlsCall::Born { odcid: od }];
        assert(log_ext(b, q.log));
        assert(b[0] is Born);
        assert(q.log[0] == b[0]);
        assert(q.log.len() > 1);
        assert(!(q.log[1] is Fed));
        assert(kept(q.log[1]));
        assert forall|k: int| 1 <= k < q.log.len() && (#[trigger] q.log[k]) is Fed implies q.log[k]->Fed_rand == rt by {
            assert(quictls::api_spec::qs_heard::heard(q.log[k], b.len(), Some(d), rt));
        }
    }
    lemma_unreset_new(o);
    assert forall|k: int| 1 <= k < q.log.len() && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_heard_home(h, q.log, 1, at, rd, 0, x, k);
    }
    lemma_ran_unreset(o, r, q.log, 1, t);
    lemma_slot_zero();
    assert(g.rx_runs()) by {
        lemma_runs_tls(g, q.tls);
        assert(ld_ok(r)) by {
            reveal(starts_at);
        }
        lemma_lossless_none(o, 0);
        reveal(Rx::rx_runs);
    }
    assert(r.first == 0) by {
        reveal(homed);
    }
    assert(r.at(0).clock == 0);
    assert(g.begun()) by {
        assert(o.steps =~= Seq::<LdStep>::empty());
        assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
        reveal_with_fuel(sents, 1);
        lemma_begun_sents(h, o, r, a, xs, n.addrs);
        assert(sync(h, cfg, l, a, r.at(0), 0, x)) by {
            reveal(sync);
            lemma_priced_none(h, cfg, l, a, r.at(0), 0, x);
            assert(frames_in(h, a) =~= Seq::<Fr>::empty());
            lemma_waits_none(h, cfg, l, r.at(0));
            lemma_nears_none(h, cfg, l, r.at(0), x);
            lemma_rulings_none(h, cfg, l, x);
        }
        assert(given_too(h, cfg, l, a, r.at(0))) by {
            reveal(given_too);
        }
        assert(homebody(h, a, x)) by {
            reveal(homebody);
        }
        assert(q.log.take(1).drop_last() =~= Seq::<TlsCall>::empty());
        assert(q.log.take(1).last() == q.log[0]);
        reveal_with_fuel(tls_fold, 2);
        reveal(Rx::begun);
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_probing_new(h, cfg, l, woven(r, n.addrs, false, 0, a, xs), r);
    lemma_rx_slot(g, n);
}

/// A log's entries are no datagrams sent.
proof fn lemma_log_unsent(log: Seq<TlsCall>, n: int, k: int, at: int, rd: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        unsent_in(log_acts(log, n, k, at, rd, m)),
    decreases k,
{
    let ys = log_acts(log, n, k, at, rd, m);
    if !(k <= n || k <= 0) {
        lemma_log_unsent(log, n, k - 1, at, rd, m);
        let xs = log_acts(log, n, k - 1, at, rd, m);
        assert forall|v: int| 0 <= v < ys.len() implies ((#[trigger] ys[v]) matches Act::Sent { ps, .. } ==> quic::api_spec::ld_sent::flying(ps).len() == 0) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            }
        }
    }
}

// ---- what HTTP/3 read and answered ----------------------------------------------------------------------------------------

/// A datagram sent, or what HTTP/3 read or answered: no act that loss recovery reads.
pub open spec fn sent_or_said(x: Act) -> bool {
    x is Sent || is_said(x)
}

proof fn lemma_grew_at(e: LdRun, r: LdRun)
    requires
        r.grew(e),
    ensures
        r.at(e.steps.len() as int) == e.now_state(),
        e.steps.len() <= r.steps.len(),
{
    reveal(LdRun::grew);
}

proof fn lemma_one_slot_addr(addrs: Map<PathId, Addr>, x: Addr)
    requires
        one_addr(addrs, 0, x),
    ensures
        slot_addr(addrs, 0) == x,
{
    lemma_slot_zero();
    assert(holds_slot(addrs, 0, 0));
}

proof fn lemma_lone_homed(q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        lone(q, 0),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        homed(q.h3s.conn.ld, 0),
{
    lemma_slot_zero();
}

proof fn lemma_roomed_rooms(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        roomed(h, cfg, l, r, addrs, tx, o, b, xs),
    ensures
        probes_waited(h, cfg, l, woven(r, addrs, tx, o, b, xs), r.now_state()),
        steps_room(h, cfg, l, r, o, stop(r, tx, o, xs, 0), b),
        forall|m: int| 1 <= m <= xs.len() ==> #[trigger] act_room(h, cfg, l, r, addrs, tx, o, b, xs, m),
{
}

proof fn lemma_slot_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, t: u64, x: Addr)
    requires
        home_slot(h, cfg, l, s, a, t, x),
    ensures
        unreset(s.q.h3s.conn.ld),
        sync(h, cfg, l, a, s.q.h3s.conn.ld.now_state(), 0, x),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        time_of(h, a) == t,
{
    reveal(home_slot);
}

proof fn lemma_slot_made(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, t: u64, x: Addr)
    requires
        lone(s.q, 0),
        one_addr(s.addrs, 0, x),
        unreset(s.q.h3s.conn.ld),
        sync(h, cfg, l, a, s.q.h3s.conn.ld.now_state(), 0, x),
        probes_waited(h, cfg, l, a, s.q.h3s.conn.ld.now_state()),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        time_of(h, a) == t,
    ensures
        home_slot(h, cfg, l, s, a, t, x),
{
    reveal(home_slot);
}

proof fn lemma_mads_later(r: LdRun, o: int, i: int, m: u64)
    requires
        mads_by(r, o, m),
        o <= i,
    ensures
        mads_by(r, i, m),
{
    reveal(mads_by);
}

/// Each of `xs` is sent or said.
#[verifier::opaque]
pub open spec fn all_sent_or_said(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v])
}

/// The first acts are woven as they are without those after them.
proof fn lemma_weave_first(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        marks_in(xs + ss, false, n) == marks_in(xs, false, n),
        weave(r, addrs, false, o, b, xs + ss, n) == weave(r, addrs, false, o, b, xs, n),
    decreases n,
{
    if n > 0 {
        lemma_weave_first(r, addrs, o, b, xs, ss, n - 1);
        assert((xs + ss)[n - 1] == xs[n - 1]);
    }
}

/// Reads and answers after acts that took every step stand as they are.
proof fn lemma_weave_said(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, n: int)
    requires
        0 <= n <= ss.len(),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
        stop(r, false, o, xs, xs.len() as int) == r.steps.len(),
        weave(r, addrs, false, o, b, xs, xs.len() as int).len() > 0,
    ensures
        marks_in(xs + ss, false, xs.len() + n) == marks_in(xs, false, xs.len() as int),
        weave(r, addrs, false, o, b, xs + ss, xs.len() + n) == weave(r, addrs, false, o, b, xs, xs.len() as int) + ss.take(n),
    decreases n,
{
    let a = weave(r, addrs, false, o, b, xs, xs.len() as int);
    let k = xs.len() as int;
    if n == 0 {
        lemma_weave_first(r, addrs, o, b, xs, ss, k);
        assert(a + ss.take(0) =~= a);
    } else {
        lemma_weave_said(r, addrs, o, b, xs, ss, n - 1);
        let y = (xs + ss)[k + n - 1];
        assert(y == ss[n - 1] && is_said(ss[n - 1]));
        assert(run_acts(r, addrs, r.steps.len() as int, r.steps.len() as int) =~= Seq::<Act>::empty());
        assert((a + ss.take(n - 1)).push(y) =~= a + ss.take(n));
        assert(a + ss.take(n) + Seq::<Act>::empty() =~= a + ss.take(n));
    }
}

proof fn lemma_time_said(h: Seq<Ev>, a: Seq<Act>, ss: Seq<Act>)
    requires
        a.len() > 0,
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        time_of(h, a + ss) == time_of(h, a),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(a + ss =~= a);
    } else {
        assert forall|v: int| 0 <= v < ss.drop_last().len() implies is_said(#[trigger] ss.drop_last()[v]) by {
            assert(ss.drop_last()[v] == ss[v]);
        }
        lemma_time_said(h, a, ss.drop_last());
        assert((a + ss).drop_last() =~= a + ss.drop_last());
        assert(is_said(ss[ss.len() - 1]));
    }
}

/// A slot whose acts `xs` took every step, with what HTTP/3 then read and answered.
pub proof fn lemma_said_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: SpecSlot, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, t: u64, x: Addr)
    requires
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, false, o, b, xs), t, x),
        stop(n.q.h3s.conn.ld, false, o, xs, xs.len() as int) == n.q.h3s.conn.ld.steps.len(),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, false, o, b, xs + ss), t, x),
{
    reveal(home_slot);
    let r = n.q.h3s.conn.ld;
    let k = r.steps.len() as int;
    let a = weave(r, n.addrs, false, o, b, xs, xs.len() as int);
    assert(run_acts(r, n.addrs, k, k) =~= Seq::<Act>::empty());
    assert(a + Seq::<Act>::empty() =~= a);
    assert(woven(r, n.addrs, false, o, b, xs) == a);
    lemma_weave_said(r, n.addrs, o, b, xs, ss, ss.len() as int);
    assert(ss.take(ss.len() as int) =~= ss);
    assert((xs + ss).len() == xs.len() + ss.len());
    assert(a + ss + Seq::<Act>::empty() =~= a + ss);
    assert(woven(r, n.addrs, false, o, b, xs + ss) == a + ss);
    assert forall|v: int| 0 <= v < ss.len() implies mute_act(#[trigger] ss[v]) && !(ss[v] is Opened) && !(ss[v] is Acked) by {
        assert(is_said(ss[v]));
    }
    lemma_mute_add(h, cfg, l, a, ss, x);
    assert(sync(h, cfg, l, a + ss, r.now_state(), 0, x)) by {
        reveal(sync);
        lemma_priced_more(h, cfg, l, a, ss, r.now_state(), 0, x);
        lemma_waits_add(h, cfg, l, a, ss, r.now_state());
        lemma_nears_add(h, cfg, l, a, ss, r.now_state(), x);
        lemma_rulings_add(h, cfg, l, x, a, ss);
    }
    lemma_time_said(h, a, ss);
    assert((a + ss)[0] == a[0]);
    assert(unsent_in(ss)) by {
        assert forall|v: int| 0 <= v < ss.len() implies ((#[trigger] ss[v]) matches Act::Sent { ps, .. } ==> quic::api_spec::ld_sent::flying(ps).len() == 0) by {
            assert(is_said(ss[v]));
        }
    }
    lemma_probing_add(h, cfg, l, a, ss, r.now_state());
}

// ---- quiet ---------------------------------------------------------------------------------------------------------------

/// The `n`th of the acts `xs`, after `a`, whose frames are `b`'s.
pub proof fn lemma_said_rulings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, n: int, x: Addr)
    requires
        rulings(h, cfg, l, x, a),
        frames_in(h, a) == frames_in(h, b),
        risen(h, b, xs),
        0 <= n < xs.len(),
        sent_or_said(xs[n]),
    ensures
        rulings(h, cfg, l, x, a + seq![xs[n]]),
{
    let ys = seq![xs[n]];
    if xs[n] is Sent {
        lemma_risen_at(h, b, xs, n);
        assert(risen(h, a, ys)) by {
            reveal(risen);
        }
        lemma_rulings_sent(h, cfg, l, x, a, xs[n]);
        assert(a.push(xs[n]) =~= a + ys);
    } else {
        lemma_rulings_add(h, cfg, l, x, a, ys);
    }
}

/// The steps to `i`, priced by the acts `a`, and those after it, by the acts they leave.
proof fn lemma_lost_extend(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        (a + ys).len() > 0,
        lost_priced(h, cfg, l, a, r, o, i, 0, x),
        lost_priced(h, cfg, l, join(a + ys, run_acts(r, addrs, i, j)), r, i, j, 0, x),
    ensures
        lost_priced(h, cfg, l, join(a + ys, run_acts(r, addrs, i, j)), r, o, j, 0, x),
{
    let zs = run_acts(r, addrs, i, j);
    lemma_lost_more(h, cfg, l, a, ys, r, o, i, 0, x);
    lemma_lost_more(h, cfg, l, a + ys, zs, r, o, i, 0, x);
    lemma_lost_join(h, cfg, l, a + ys + zs, r, o, i, j, 0, x);
}

/// Datagrams sent, each before its steps.
#[verifier::spinoff_prover]
proof fn lemma_weave_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int,
    x: Addr, t: u64)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= o <= r.steps.len(),
        hushed(r, o),
        slot_addr(addrs, 0) == x,
        sync(h, cfg, l, b, r.at(o), 0, x),
        b.len() > 0,
        all_sent_or_said(xs),
        risen(h, b, xs),
        0 <= n <= xs.len(),
        tied(sents(r.steps), flights(h, b) + flights(h, xs), addrs),
        lost_by(r, o, t),
        t <= time_of(h, b),
        given_too(h, cfg, l, b, r.at(o)),
        steps_room(h, cfg, l, r, o, stop(r, tx, o, xs, 0), b),
        forall|m: int| 1 <= m <= n ==> #[trigger] act_room(h, cfg, l, r, addrs, tx, o, b, xs, m),
        starts_at(h, r, tx, o, b, xs, addrs),
        mads_by(r, o, their_mad(tls(h, cfg, l, b).1)),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n);
            &&& tls(h, cfg, l, a) == tls(h, cfg, l, b)
            &&& lost_priced(h, cfg, l, a, r, o, stop(r, tx, o, xs, n), 0, x)
            &&& o <= stop(r, tx, o, xs, n) <= r.steps.len()
            &&& sync(h, cfg, l, a, r.at(stop(r, tx, o, xs, n)), 0, x)
            &&& a.len() > 0 && a[0] == b[0]
            &&& time_of(h, a) == time_of(h, b)
            &&& frames_in(h, a) == frames_in(h, b)
            &&& flights(h, a) == flights(h, b) + flights(h, xs.take(n))
            &&& given_too(h, cfg, l, a, r.at(o))
        }),
    decreases n,
{
    let j = stop(r, tx, o, xs, n);
    let s = r.steps;
    if n == 0 {
        lemma_nth_mono(s, tx, o, 0, 0);
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + Seq::<Flown>::empty() =~= flights(h, b));
        lemma_quiet_timely(h, cfg, l, r, addrs, o, o, j, b, flights(h, b) + flights(h, xs), t);
        lemma_weave_ready(h, r, addrs, tx, o, b, xs);
        lemma_quiet_steps(h, cfg, l, r, addrs, o, j, b, x, flights(h, b) + flights(h, xs));
        lemma_weave_tls(h, cfg, l, r, addrs, o, j, b, Seq::empty());
    } else {
        lemma_weave_quiet(h, cfg, l, r, addrs, tx, o, b, xs, n - 1, x, t);
        let i = stop(r, tx, o, xs, n - 1);
        lemma_nth_mono(s, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let y = xs[n - 1];
        let ys = seq![y];
        assert(sent_or_said(y)) by {
            reveal(all_sent_or_said);
        }
        assert(put(a, y) =~= a + ys);
        assert(act_room(h, cfg, l, r, addrs, tx, o, b, xs, n));
        assert forall|v: int| 0 <= v < ys.len() implies mute_act(#[trigger] ys[v]) by {}
        lemma_mute_add(h, cfg, l, a, ys, x);
        assert(sync(h, cfg, l, a + ys, r.at(i), 0, x)) by {
            reveal(sync);
            lemma_priced_more(h, cfg, l, a, ys, r.at(i), 0, x);
            lemma_waits_add(h, cfg, l, a, ys, r.at(i));
            lemma_nears_add(h, cfg, l, a, ys, r.at(i), x);
            lemma_said_rulings(h, cfg, l, a, b, xs, n - 1, x);
        }
        assert((a + ys).drop_last() =~= a);
        assert(hushed(r, i)) by {
            reveal(hushed);
        }
        assert(xs.take(n).drop_last() =~= xs.take(n - 1));
        assert(xs.take(n).last() == y);
        assert(flights(h, a + ys) =~= flights(h, b) + flights(h, xs.take(n)));
        lemma_flights_first(h, b, xs, n);
        assert(lost_by(r, i, t)) by {
            reveal(lost_by);
        }
        lemma_given_add(h, cfg, l, a, ys, r.at(o));
        assert(!(y is Tls));
        lemma_tls_rec(h, cfg, l, a, ys);
        lemma_mads_later(r, o, i, their_mad(tls(h, cfg, l, a + ys).1));
        lemma_quiet_timely(h, cfg, l, r, addrs, o, i, j, a + ys, flights(h, b) + flights(h, xs), t);
        lemma_step_ready(h, r, addrs, tx, o, b, xs, n);
        lemma_quiet_steps(h, cfg, l, r, addrs, i, j, a + ys, x, flights(h, b) + flights(h, xs));
        lemma_weave_tls(h, cfg, l, r, addrs, i, j, a + ys, Seq::empty());
        lemma_lost_extend(h, cfg, l, r, addrs, o, i, j, a, ys, x);
    }
}

/// What `lemma_quiet_steps` needs where the first steps begin.
proof fn lemma_weave_ready(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, addrs),
    ensures
        all_judged(h, b),
        agrees(b, r, o),
        flights(h, b).is_prefix_of(flights(h, b) + flights(h, xs)),
        sents(r.steps.take(stop(r, tx, o, xs, 0))).len() <= flights(h, b).len(),
{
    lemma_far(h, r, tx, o, b, xs, addrs, 0);
    lemma_flights_marks(h, xs, 0);
    reveal(starts_at);
    let fs = flights(h, b) + flights(h, xs);
    assert(fs.take(flights(h, b).len() as int) =~= flights(h, b));
}

/// ... and where the steps after the `n`th act do.
proof fn lemma_step_ready(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, addrs),
        0 < n <= xs.len(),
        sent_or_said(xs[n - 1]),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n - 1) + seq![xs[n - 1]];
            &&& all_judged(h, a)
            &&& agrees(a, r, stop(r, tx, o, xs, n - 1))
            &&& sents(r.steps.take(stop(r, tx, o, xs, n))).len() <= flights(h, a).len()
        }),
{
    let a = weave(r, addrs, tx, o, b, xs, n - 1);
    let y = xs[n - 1];
    lemma_judged_weave(h, r, addrs, tx, o, b, xs, addrs, n - 1);
    lemma_judged_put(h, a, y);
    lemma_far(h, r, tx, o, b, xs, addrs, n);
    lemma_flights_marks(h, xs, n - 1);
    lemma_flights_put(h, a, y);
    assert(put(a, y) =~= a + seq![y]);
    assert(flights(h, a + seq![y]) =~= flights(h, b) + flights(h, xs.take(n)));
}

/// The steps' acts leave TLS alone.
proof fn lemma_weave_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, a: Seq<Act>, b: Seq<Act>)
    ensures
        tls(h, cfg, l, join(a, run_acts(r, addrs, i, j))) == tls(h, cfg, l, a),
{
    let ys = run_acts(r, addrs, i, j);
    lemma_steps_rec(r, addrs, i, j);
    assert forall|t: int| 0 <= t < ys.len() implies !((#[trigger] ys[t]) is Tls) by {
        assert(is_rec(ys[t]));
    }
    lemma_tls_rec(h, cfg, l, a, ys);
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        assert(Seq::<Act>::empty() + ys =~= ys);
    }
}

proof fn lemma_flights_first(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        (flights(h, b) + flights(h, xs.take(n))).is_prefix_of(flights(h, b) + flights(h, xs)),
    decreases xs.len(),
{
    if n == xs.len() {
        assert(xs.take(n) =~= xs);
    } else {
        lemma_flights_first(h, b, xs.drop_last(), n);
        assert(xs.drop_last().take(n) =~= xs.take(n));
        let (p, q) = (flights(h, b) + flights(h, xs.drop_last()), flights(h, b) + flights(h, xs));
        assert(q.take(p.len() as int) =~= p);
    }
}

/// A loss that a timeout found by `t`, no later than the last clock reading.
proof fn lemma_quiet_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int, a: Seq<Act>, fs: Seq<Flown>, t: u64)
    requires
        ld_ok(r),
        0 <= o <= i <= j <= r.steps.len(),
        given_too(h, cfg, l, a, r.at(o)),
        tied(sents(r.steps), fs, addrs),
        flights(h, a).is_prefix_of(fs),
        lost_by(r, i, t),
        t <= time_of(h, a),
        mads_by(r, i, their_mad(tls(h, cfg, l, a).1)),
    ensures
        timely(h, cfg, l, a, r, i, j),
{
    reveal(mads_by);
    reveal(lost_by);
    lemma_given_on(h, cfg, l, a, r, o, i);
    lemma_timely(h, cfg, l, a, r, i, j, fs, addrs, t);
}

proof fn lemma_quiet_steps(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, a: Seq<Act>, x: Addr, fs: Seq<Flown>)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= i <= j <= r.steps.len(),
        hushed(r, i),
        slot_addr(addrs, 0) == x,
        sync(h, cfg, l, a, r.at(i), 0, x),
        a.len() > 0,
        timely(h, cfg, l, a, r, i, j),
        steps_room(h, cfg, l, r, i, j, a),
        all_judged(h, a),
        agrees(a, r, i),
        tied(sents(r.steps), fs, addrs),
        flights(h, a).is_prefix_of(fs),
        sents(r.steps.take(j)).len() <= flights(h, a).len(),
    ensures
        sync(h, cfg, l, join(a, run_acts(r, addrs, i, j)), r.at(j), 0, x),
        lost_priced(h, cfg, l, join(a, run_acts(r, addrs, i, j)), r, i, j, 0, x),
        join(a, run_acts(r, addrs, i, j)).len() > 0,
        frames_in(h, join(a, run_acts(r, addrs, i, j))) == frames_in(h, a),
        join(a, run_acts(r, addrs, i, j))[0] == a[0],
        time_of(h, join(a, run_acts(r, addrs, i, j))) == time_of(h, a),
        flights(h, join(a, run_acts(r, addrs, i, j))) == flights(h, a),
        forall|s: LdState| given_too(h, cfg, l, a, s) ==> #[trigger] given_too(h, cfg, l, join(a, run_acts(r, addrs, i, j)), s),
{
    reveal(hushed);
    assert forall|m: int| i <= m < j && (#[trigger] r.steps[m]).act is Lost implies agrees(a + run_acts(r, addrs, i, m), r, m) by {
        lemma_sents_grow(r.steps, m, j);
        assert(sent_by(h, a, r, m, fs, addrs));
        lemma_judged_add(h, a, r, addrs, i, m, fs, addrs);
    }
    lemma_calm_range(h, cfg, l, a, r, i, j, addrs, 0, x);
    lemma_steps_rec(r, addrs, i, j);
    lemma_time_rec(h, a, run_acts(r, addrs, i, j));
    lemma_rec_idle(h, a, run_acts(r, addrs, i, j));
    assert forall|s: LdState| given_too(h, cfg, l, a, s) implies #[trigger] given_too(h, cfg, l, join(a, run_acts(r, addrs, i, j)), s) by {
        lemma_given_add(h, cfg, l, a, run_acts(r, addrs, i, j), s);
    }
}

proof fn lemma_time_rec(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        a.len() > 0,
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        time_of(h, a + ys) == time_of(h, a),
        frames_in(h, a + ys) == frames_in(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        assert forall|v: int| 0 <= v < ys.drop_last().len() implies is_rec(#[trigger] ys.drop_last()[v]) by {
            assert(ys.drop_last()[v] == ys[v]);
        }
        lemma_time_rec(h, a, ys.drop_last());
        assert((a + ys).drop_last() =~= a + ys.drop_last());
        assert(is_rec(ys[ys.len() - 1]));
        assert(frames_in(h, a + ys) =~= frames_in(h, a));
    }
}

/// A slot takes steps that no frame made, and may send.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, xs: Seq<Act>, tx: bool, t: u64, x: Addr)
    requires
        home_slot(h, cfg, l, s, a, t, x),
        ld_ok(n.q.h3s.conn.ld),
        n.q.h3s.conn.v_phase_spec() is Open,
        n.q.h3s.conn.ld.grew(s.q.h3s.conn.ld),
        hushed(n.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int),
        lone(n.q, 0),
        one_addr(n.addrs, 0, x),
        all_sent_or_said(xs),
        risen(h, a, xs),
        tied(sents(n.q.h3s.conn.ld.steps), flights(h, a) + flights(h, xs), n.addrs),
        lost_by(n.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int, n.q.h3s.conn.now),
        n.q.h3s.conn.now <= t,
        given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state()),
        roomed(h, cfg, l, n.q.h3s.conn.ld, n.addrs, tx, s.q.h3s.conn.ld.steps.len() as int, a, xs),
        starts_at(h, n.q.h3s.conn.ld, tx, s.q.h3s.conn.ld.steps.len() as int, a, xs, n.addrs),
        mads_by(n.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int, their_mad(tls(h, cfg, l, a).1)),
    ensures
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, tx, s.q.h3s.conn.ld.steps.len() as int, a, xs), t, x),
        lost_priced(h, cfg, l, woven(n.q.h3s.conn.ld, n.addrs, tx, s.q.h3s.conn.ld.steps.len() as int, a, xs), n.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int,
            n.q.h3s.conn.ld.steps.len() as int, 0, x),
{
    lemma_slot_parts(h, cfg, l, s, a, t, x);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let (o, k) = (e.steps.len() as int, r.steps.len() as int);
    lemma_slot_zero();
    lemma_grew_at(e, r);
    assert(unreset(r)) by {
        reveal(hushed);
        lemma_unreset_on(e, r);
    }
    lemma_one_slot_addr(n.addrs, x);
    let v = n.q.h3s.conn.now;
    lemma_lone_homed(n.q);
    lemma_roomed_rooms(h, cfg, l, r, n.addrs, tx, o, a, xs);
    lemma_weave_quiet(h, cfg, l, r, n.addrs, tx, o, a, xs, xs.len() as int, x, v);
    let i = stop(r, tx, o, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
    assert(lost_by(r, i, v)) by {
        reveal(lost_by);
    }
    let w = weave(r, n.addrs, tx, o, a, xs, xs.len() as int);
    lemma_mads_later(r, o, i, their_mad(tls(h, cfg, l, w).1));
    lemma_quiet_timely(h, cfg, l, r, n.addrs, o, i, k, weave(r, n.addrs, tx, o, a, xs, xs.len() as int), flights(h, a) + flights(h, xs), v);
    lemma_judged_weave(h, r, n.addrs, tx, o, a, xs, n.addrs, xs.len() as int);
    lemma_far(h, r, tx, o, a, xs, n.addrs, xs.len() as int);
    assert(r.steps.take(k) =~= r.steps);
    assert(xs.take(xs.len() as int) =~= xs);
    assert(hushed(r, i)) by {
        reveal(hushed);
    }
    lemma_quiet_steps(h, cfg, l, r, n.addrs, i, k, weave(r, n.addrs, tx, o, a, xs, xs.len() as int), x, flights(h, a) + flights(h, xs));
    assert(w + Seq::<Act>::empty() =~= w);
    lemma_lost_extend(h, cfg, l, r, n.addrs, o, i, k, w, Seq::empty(), x);
    lemma_slot_made(h, cfg, l, n, woven(r, n.addrs, tx, o, a, xs), t, x);
}

// ---- the clock -----------------------------------------------------------------------------------------------------------

/// The clock is read, and nothing else.
pub proof fn lemma_tick_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, at: int, t: u64, x: Addr)
    requires
        home_slot(h, cfg, l, s, a, t, x),
    ensures
        home_slot(
            h,
            cfg,
            l,
            s,
            woven(s.q.h3s.conn.ld, s.addrs, false, s.q.h3s.conn.ld.steps.len() as int, a, seq![Act::Tick { at }]),
            ev_now(h[at]),
            x,
        ),
{
    reveal(home_slot);
    let r = s.q.h3s.conn.ld;
    let k = r.steps.len() as int;
    let y = Act::Tick { at };
    let ys = seq![y];
    let e = Seq::<Act>::empty();
    assert(run_acts(r, s.addrs, k, k) =~= e);
    assert(a + e =~= a);
    let b = a.push(y);
    assert(b + e =~= b);
    assert(b.drop_last() =~= a);
    reveal_with_fuel(weave, 2);
    assert(weave(r, s.addrs, false, k, a, ys, 0) == a);
    assert(weave(r, s.addrs, false, k, a, ys, 1) == b);
    assert(woven(r, s.addrs, false, k, a, ys) == b);
    assert(b =~= a + ys);
    assert forall|v: int| 0 <= v < ys.len() implies mute_act(#[trigger] ys[v]) by {}
    lemma_mute_add(h, cfg, l, a, ys, x);
    assert(b[0] == a[0]);
    reveal(sync);
    lemma_priced_more(h, cfg, l, a, ys, r.now_state(), 0, x);
    lemma_waits_add(h, cfg, l, a, ys, r.now_state());
    lemma_nears_add(h, cfg, l, a, ys, r.now_state(), x);
    lemma_rulings_add(h, cfg, l, x, a, ys);
    assert(unsent_in(ys));
    lemma_probing_add(h, cfg, l, a, ys, r.now_state());
}

} // verus!
