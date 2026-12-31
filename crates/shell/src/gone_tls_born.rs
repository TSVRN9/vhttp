//! `master::gone_ok` of a connection whose handshake TLS failed in its first datagram, packets of which may have had ACKs: `gone_tls` asks
//! there that none had. We had sent nothing, so an ACK gave no round-trip sample (RFC 9002 §5.1) and the period kept is three initial probe
//! timeouts. "Its first datagram" is said by the random bytes TLS read: those of a turn before that of the datagram the life was born with.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{lemma_from_home, lemma_unit_rec};
use crate::gone_kept::*;
use crate::gone_kept::heard_at;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_tls::*;
use crate::woven::lemma_strip_cat;
use crate::gone_told::*;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::{rtt_base, rtt_init};
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// Frames that start no estimate again and have us retire no connection ID. An ACK may be among them.
pub open spec fn calm_frames(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is PathResponse) && !quic::conn::retires(fs[j])
}

pub open spec fn calm(x: Act) -> bool {
    x matches Act::Opened { p, .. } ==> calm_frames(p.frames)
}

pub open spec fn calm_acts(a: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < a.len() ==> calm(#[trigger] a[v])
}

/// TLS read the first `e` acts' bytes with random bytes of a turn before the life's first datagram.
pub open spec fn drawn_before(a: Seq<Act>, e: int, b: int) -> bool {
    forall|v: int| 0 <= v < e && v < a.len() ==> ((#[trigger] a[v]) matches Act::Tls { rand, .. } ==> rand < b)
}

/// A handshake that failed in the first datagram ended the connection, and no other ground of a drop is there.
pub open spec fn closed_tls_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& exists|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e) && drawn_before(a, e, born(l))
    &&& calm_acts(a)
    &&& !was_reset(a) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
}

// =====================================================================================================================
// Acts and logs
// =====================================================================================================================

spec fn calm_log(x: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> calm_frames(p.frames))
}

proof fn lemma_calm_push(x: Seq<TlsCall>, e: TlsCall)
    ensures
        calm_log(x.push(e)) <==> calm_log(x) && (e matches TlsCall::Got { p, .. } ==> calm_frames(p.frames)),
{
    let y = x.push(e);
    assert(y[x.len() as int] == e);
    if calm_log(y) {
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> calm_frames(p.frames)) by {
            assert(y[i] == x[i]);
        }
    }
}

proof fn lemma_calm_norm(x: Seq<TlsCall>)
    ensures
        calm_log(norm(x)) <==> calm_log(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        lemma_calm_norm(y);
        assert(x =~= y.push(x.last()));
        lemma_calm_push(y, x.last());
        if kept(x.last()) {
            lemma_calm_push(norm(y), plain(x.last(), seen_in(y, x.last())));
        }
    }
}

proof fn lemma_calm_pkts(x: Seq<TlsCall>)
    requires
        calm_log(x),
    ensures
        forall|i: int| 0 <= i < got_pkts(x).len() ==> calm_frames((#[trigger] got_pkts(x)[i]).frames),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        assert(x =~= y.push(x.last()));
        lemma_calm_push(y, x.last());
        lemma_calm_pkts(y);
    }
}

/// A connection whose acts are such has such a log, and no packet had it retire anything.
proof fn lemma_calm_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, l, q.log),
        calm_acts(l.acts),
        quictls::api_spec::qs_link::pkts_told(q),
    ensures
        quictls::qsg::born_rtt::unprobed_log(q.log),
        q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(q.h3s.conn.rx_log.last()),
{
    let r = raw(h, l.acts);
    assert(calm_log(r)) by {
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i] matches TlsCall::Got { p, .. } ==> calm_frames(p.frames)) by {
            assert(calm(l.acts[i]));
        }
    }
    lemma_calm_norm(r);
    lemma_calm_norm(q.log);
    assert(norm(r) == norm(q.log)) by {
        reveal(told_by);
    }
    assert forall|i: int| 0 <= i < q.log.len() implies (#[trigger] q.log[i] matches TlsCall::Got { p, .. } ==> quictls::qsg::born_rtt::unprobed(p.frames)) by {
        if q.log[i] is Got {
            assert(calm_frames(q.log[i]->Got_p.frames));
        }
    }
    let c = q.h3s.conn;
    if c.rx_log.len() > 0 {
        lemma_calm_pkts(q.log);
        let n = c.rx_log.len() - 1;
        assert(quictls::api_spec::qs_link::rx_pkts(c) == got_pkts(q.log)) by {
            reveal(quictls::api_spec::qs_link::pkts_told);
        }
        assert(quictls::api_spec::qs_link::rx_pkts(c)[n] == c.rx_log.last().p);
        assert(calm_frames(c.rx_log.last().p.frames));
    }
}

/// The acts `f` of the life's first, and what the view's life holds: all of them calm.
proof fn lemma_calm_view(l: Life, f: Seq<Act>, b: Seq<Act>)
    requires
        calm_acts(l.acts.drop_last()),
        l.acts.len() > 0 && l.acts.last() is Gone,
        f.is_prefix_of(l.acts),
        strip(f) == strip(b),
    ensures
        calm_acts(f),
        calm_acts(b),
{
    assert forall|v: int| 0 <= v < f.len() implies calm(#[trigger] f[v]) by {
        assert(f[v] == l.acts[v]);
        if v < l.acts.len() - 1 {
            assert(l.acts.drop_last()[v] == l.acts[v]);
        }
    }
    assert forall|v: int| 0 <= v < b.len() implies calm(#[trigger] b[v]) by {
        if b[v] is Opened {
            let n = lemma_place(f, b, v);
            assert(calm(f[n]));
            assert(blank(f[n]) == blank(b[v]));
        }
    }
}

proof fn lemma_no_pkts(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|v: int| 0 <= v < a.len() ==> !((#[trigger] a[v]) is Sent),
    ensures
        pkts(h, a).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert forall|v: int| 0 <= v < q.len() implies !((#[trigger] q[v]) is Sent) by {
            assert(q[v] == a[v]);
        }
        lemma_no_pkts(h, q);
        assert(!(a[a.len() - 1] is Sent));
    }
}

// =====================================================================================================================
// The connection that the datagram made
// =====================================================================================================================

/// Its acts until then: we sent nothing among them.
#[verifier::spinoff_prover]
proof fn lemma_born_unsent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
    ensures
        forall|v: int| 0 <= v < whole_of(run, units, m + 1)[j].len() ==> !((#[trigger] whole_of(run, units, m + 1)[j][v]) is Sent),
{
    hide(server_ok_run);
    let f = whole_of(run, units, m + 1)[j];
    let w = led_of(run, units, m + 1).0.ls[j].acts;
    let (ys, ss) = lemma_born_log(h, cfg, run, units, m, c, j);
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    lemma_born_said(h, cfg, run, units, m, c, j, ys, ss);
    assert forall|v: int| 0 <= v < f.len() implies !((#[trigger] f[v]) is Sent) by {
        if f[v] is Sent {
            let u = lemma_strip_has(f, v);
            let i = lemma_strip_from(w, u);
            assert(blank(w[i]) == blank(f[v]));
            assert(w[i] is Sent);
            if i < ys.len() {
                assert(w[i] == ys[i]);
            } else {
                assert(w[i] == ss[i - ys.len()]);
            }
        }
    }
}

/// What HTTP/3 said of that datagram sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, ys: Seq<Act>, ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, m + 1).0.ls[j].acts == ys + ss,
        forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent),
    ensures
        forall|v: int| 0 <= v < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !((#[trigger] led_of(run, units, m + 1).0.ls[j].acts[v]) is Sent),
{
    hide(server_ok_run);
    let (old, new) = (run[m], run[m + 1]);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let q = new.slots[c].q;
    lemma_went_on(h, cfg, run, units, m);
    lemma_unit_of(h, cfg, run, units, m);
    assert(acts_as(w1, acts_next(old, units[m], new, w))) by {
        reveal(crate::slept::went_on);
    }
    let said = lemma_born_acts(old, units[m], new, w, w1, c);
    let at = old.hist.len() as int;
    let got = log_acts(q.log, 1, q.log.len() as int, at, draw_ix(old.hist), 0);
    lemma_log_none_sent(q.log, 1, q.log.len() as int, at, draw_ix(old.hist), 0);
    let acts = w1.ls[j].acts;
    assert(acts == got + said);
    assert forall|v: int| 0 <= v < acts.len() implies !((#[trigger] acts[v]) is Sent) by {
        if v < got.len() {
            assert(acts[v] == got[v]);
        } else {
            assert(acts[v] == said[v - got.len()]);
            assert(is_said(said[v - got.len()]));
        }
    }
}

/// The server's side of that end: its probe timeout, and its period.
#[verifier::spinoff_prover]
proof fn lemma_born_server(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        calm_acts(ls[j].acts.drop_last()),
        one_address(h, ls[j], x),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], ls[j].acts.drop_last().take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_there_prefix(h, cfg, run, units, ls, m, c, j, e);
    assert(f1.is_prefix_of(l.acts)) by {
        lemma_viewed_prefix(h, cfg, run, units, ls, m + 1, c, j);
    }
    let b = l.acts.drop_last().take(e);
    assert(pkts(h, b).len() == 0) by {
        lemma_born_unsent(h, cfg, run, units, ls, m, c, j);
        assert forall|v: int| 0 <= v < b.len() implies !((#[trigger] b[v]) is Sent) by {
            assert(b[v] == f1.take(e)[v]);
        }
        lemma_no_pkts(h, b);
    }
    lemma_born_slot(h, cfg, run, units, ls, m, c, j, x, b);
}

/// ... from the call that accepted it.
#[verifier::spinoff_prover]
proof fn lemma_born_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        calm_acts(ls[j].acts.drop_last()),
        pkts(h, b).len() == 0,
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let (old, new) = (run[m], run[m + 1]);
    let q = new.slots[c].q;
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_unit_of(h, cfg, run, units, m);
    lemma_born_is(old, units[m], new, led_of(run, units, m).0, c);
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[m], new, c);
    assert(now == old.last_now);
    assert(new.cfg.chains == cfg.chains) by {
        lemma_cfg_upto(h, cfg, run, units, m + 1);
    }
    lemma_calm_after(h, cfg, run, units, ls, m + 1, c, j);
    quictls::qsg::born_rtt::lemma_born_rtt_unsent(d, 0, now, r, tp, q, ev);
    assert(quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls)) by {
        reveal(accepted_ok);
    }
    lemma_goes_by(q);
    assert(tls(h, cfg, l, f1).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        lemma_answers(cfg.chains, l.tp, q);
    }
    let s1 = new.slots[c];
    assert(s1.addrs.contains_key(0));
    assert(crate::slot_paths::slot_on_paths(s1)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_slot_zero();
    assert(crate::born_rtt::unasking(pkts(h, b)));
    crate::born_rtt::lemma_mute_rtt(h, cfg, l, b, x);
    crate::mad_heard::lemma_mad_heard(cfg.chains, l.tp, q);
    crate::gone_tls::lemma_floor_by(s1, tls(h, cfg, l, f1).1, rtt(h, cfg, l, b, x));
    lemma_born_end(h, cfg, run, units, m, c, d, now, r, tp, ev);
}

/// The connection at view `k`, by the acts until then: its log has no such frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_calm_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].cfg.chains == cfg.chains,
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        calm_acts(ls[j].acts.drop_last()),
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        quictls::qsg::born_rtt::unprobed_log(run[k].slots[c].q.log),
        run[k].slots[c].q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(run[k].slots[c].q.h3s.conn.rx_log.last()),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let w = led_of(run, units, k).0;
    lemma_calm_view(ls[j], whole_of(run, units, k)[j], w.ls[j].acts);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    let q = run[k].slots[c].q;
    assert(told_by(h, run[k].cfg.chains, w.ls[j], q.log) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    lemma_calm_told(h, cfg, w.ls[j], q);
}

/// The two lives, with loss recovery's acts and without, were born with one datagram.
proof fn lemma_same_born(t: Life, z: Life)
    requires
        same_life(t, z),
        z.acts.len() > 0,
    ensures
        born(z) == born(t),
{
    reveal(same_life);
    assert(t.acts.len() > 0) by {
        lemma_strip_first(z.acts);
    }
    lemma_strip_first(t.acts);
    lemma_strip_first(z.acts);
}

proof fn lemma_strip_first(a: Seq<Act>)
    requires
        starts(a),
        a.len() > 0,
    ensures
        strip(a).len() > 0,
        strip(a)[0] == blank(a[0]),
    decreases a.len(),
{
    reveal_with_fuel(strip, 2);
    if a.len() > 1 {
        lemma_strip_first(a.drop_last());
    }
}

// =====================================================================================================================
// A connection that was there read TLS with a later turn's bytes
// =====================================================================================================================

/// The life of the view was born before it.
#[verifier::spinoff_prover]
proof fn lemma_born_by(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
    ensures
        born(ts[j]) < run[p].hist.len(),
        run[p].hist[born(ts[j])] is Recv,
{
    hide(server_ok_run);
    let w = led_of(run, units, p).0;
    lemma_led_heard(h, cfg, run, units, p);
    crate::named::lemma_later(h, cfg, run, units, p, units.len() as int);
    reveal(lives_are);
    assert(ticks_ok(run[p].hist, w.ls[j])) by {
        reveal(world_ok);
    }
    assert(life_grows(w.ls[j], ts[j])) by {
        reveal(crate::named::later);
    }
    assert(ts[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
    crate::client_reset::lemma_view_told(h, cfg, run, units, p, c);
    assert(run[p].hist[born(w.ls[j])] is Recv) by {
        reveal(crate::client_reset::life_like);
    }
}

/// The turn of a unit that hears began after that datagram.
#[verifier::spinoff_prover]
proof fn lemma_drawn_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, b: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        b < run[m].hist.len(),
        0 <= b ==> run[m].hist[b] is Recv,
    ensures
        b < draw_ix(run[m].hist),
{
    hide(server_ok_run);
    let (old, u) = (run[m], units[m]);
    lemma_unit_of(h, cfg, run, units, m);
    assert(old.hist.len() > 0 && old.hist[0] is Start) by {
        assert(run[0].hist[0] is Start && run[0].hist.len() == 1) by {
            reveal(server_ok_run);
        }
        crate::taken::lemma_prefix(h, cfg, run, units, 0);
        crate::taken::lemma_prefix(h, cfg, run, units, m);
        assert(h.take(1)[0] == h[0]);
        assert(h.take(old.hist.len() as int)[0] == h[0]);
    }
    let at = choose|at: (int, int)| #[trigger] crate::theorem::drew_at(old.hist, u, at);
    crate::came::lemma_turn_at(old.hist, u, at);
    crate::exact::lemma_draw_ix(old.hist, at.0);
}

/// The acts the unit added read TLS with the turn's bytes.
#[verifier::spinoff_prover]
proof fn lemma_new_rand(f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, r: int, v: int)
    requires
        f0.is_prefix_of(f1),
        f0.len() <= v < f1.len(),
        strip(f0) == strip(w0),
        strip(f1) == strip(w1),
        w1 == w0 + (ys + r1),
        forall|i: int| 0 <= i < ys.len() ==> ((#[trigger] ys[i]) matches Act::Tls { rand, .. } ==> rand == r),
        forall|i: int| 0 <= i < r1.len() ==> !((#[trigger] r1[i]) is Tls),
        f1[v] is Tls,
    ensures
        f1[v]->Tls_rand == r,
{
    let k0 = f0.len() as int;
    let t = f1.skip(k0);
    let nw = ys + r1;
    assert(strip(t) == strip(nw)) by {
        assert(f1 =~= f0 + t);
        lemma_strip_cat(f0, t);
        lemma_strip_cat(w0, nw);
        assert(strip(t) =~= strip(f1).skip(strip(f0).len() as int));
        assert(strip(nw) =~= strip(w1).skip(strip(w0).len() as int));
    }
    assert(t[v - k0] == f1[v]);
    let u = lemma_strip_has(t, v - k0);
    let i = lemma_strip_from(nw, u);
    assert(blank(nw[i]) == blank(f1[v]));
    assert(nw[i] == f1[v]);
    if i < ys.len() {
        assert(nw[i] == ys[i]);
    } else {
        assert(nw[i] == r1[i - ys.len()]);
    }
}

proof fn lemma_log_rand(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> ((#[trigger] log_acts(log, n, k, at, r, m)[i]) matches Act::Tls { rand, .. }
            ==> rand == r),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_rand(log, n, k - 1, at, r, m);
    }
}

/// Acts none of which hands TLS anything leave it as it was.
proof fn lemma_tls_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, e: int)
    requires
        0 <= n <= e <= a.len(),
        forall|v: int| n <= v < e ==> !((#[trigger] a[v]) is Tls),
    ensures
        tls(h, cfg, l, a.take(e)) == tls(h, cfg, l, a.take(n)),
    decreases e,
{
    if e > n {
        let y = a.take(e);
        assert(y.drop_last() =~= a.take(e - 1));
        assert(y.last() == a[e - 1]);
        lemma_tls_still(h, cfg, l, a, n, e - 1);
        reveal_with_fuel(tls, 1);
    }
}

/// The unit's acts: `ys` of its log, which read TLS with the turn's bytes, and then `r1`, which reads it nothing.
#[verifier::opaque]
spec fn turn_added(f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, r: int) -> bool {
    &&& f0.is_prefix_of(f1)
    &&& strip(f0) == strip(w0)
    &&& strip(f1) == strip(w1)
    &&& w1 == w0 + (ys + r1)
    &&& forall|i: int| 0 <= i < ys.len() ==> ((#[trigger] ys[i]) matches Act::Tls { rand, .. } ==> rand == r)
    &&& forall|i: int| 0 <= i < r1.len() ==> !((#[trigger] r1[i]) is Tls)
}

/// Acts that failed TLS, none of which before `e` read it bytes of the turn `r` or later.
proof fn lemma_no_turn(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, r: int, e: int)
    requires
        turn_added(f0, f1, w0, w1, ys, r1, r),
        f1.is_prefix_of(l.acts),
        l.acts.len() > 0 && l.acts.last() is Gone,
        f0.len() <= e <= f1.len(),
        e < l.acts.len(),
        born(l) < r,
        drawn_before(l.acts.drop_last(), e, born(l)),
        tls(h, cfg, l, f0).2 is None,
        tls(h, cfg, l, f1) == tls(h, cfg, l, l.acts.drop_last().take(e)),
        tls(h, cfg, l, f1).2 is Some,
    ensures
        false,
{
    hide(tls);
    reveal(turn_added);
    let a = l.acts.drop_last();
    assert forall|v: int| f0.len() <= v < e implies !((#[trigger] a[v]) is Tls) by {
        assert(a[v] == f1[v]) by {
            assert(f1[v] == l.acts[v]);
        }
        if a[v] is Tls {
            lemma_new_rand(f0, f1, w0, w1, ys, r1, r, v);
        }
    }
    lemma_tls_still(h, cfg, l, a, f0.len() as int, e);
    assert(a.take(f0.len() as int) =~= f0) by {
        assert forall|v: int| 0 <= v < f0.len() implies a[v] == f0[v] by {
            assert(f1[v] == f0[v] && f1[v] == l.acts[v]);
        }
    }
}

/// The unit added what its log says, and then what HTTP/3 said.
#[verifier::spinoff_prover]
proof fn lemma_turn_parts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int) -> (res: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        hears(run[m], units[m], run[m + 1], c),
    ensures
        led_of(run, units, m + 1).0.ls[j].acts == led_of(run, units, m).0.ls[j].acts + (res.0 + res.1),
        forall|i: int| 0 <= i < res.0.len() ==> ((#[trigger] res.0[i]) matches Act::Tls { rand, .. } ==> rand == draw_ix(run[m].hist)),
        forall|i: int| 0 <= i < res.1.len() ==> !((#[trigger] res.1[i]) is Tls),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    lemma_went_on(h, cfg, run, units, m);
    let (r0, r1) = lemma_unit_parts(h, run[m], units[m], run[m + 1], w, w1, c, j);
    let (w0, v1) = (w.ls[j].acts, w1.ls[j].acts);
    assert(v1 =~= w0 + (r0 + r1));
    let log = run[m + 1].slots[c].q.log;
    lemma_log_rand(log, run[m].slots[c].q.log.len() as int, log.len() as int, heard_at(run[m], units[m], w, c), draw_ix(run[m].hist), w0.len());
    assert forall|i: int| 0 <= i < r1.len() implies !((#[trigger] r1[i]) is Tls) by {
        assert(is_said(r1[i]));
    }
    (r0, r1)
}

/// What the unit that failed TLS added to a connection that was there.
#[verifier::spinoff_prover]
proof fn lemma_turn_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    -> (res: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        hears(run[m], units[m], run[m + 1], c),
        !(units[m] is Observe),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
    ensures
        turn_added(whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts,
            res.0, res.1, draw_ix(run[m].hist)),
        whole_of(run, units, m)[j].is_prefix_of(whole_of(run, units, m + 1)[j]),
{
    hide(server_ok_run);
    let step = lemma_unit_step(h, cfg, run, units, m, c, j);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (r0, r1) = lemma_turn_parts(h, cfg, run, units, m, c, j);
    let (w0, v1) = (w.ls[j].acts, w1.ls[j].acts);
    lemma_view_strip(h, cfg, run, units, ls, m, c, j);
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    reveal(turn_added);
    (r0, r1)
}

/// The turn that added `ys` did not end the handshake, for its draw came after the birth's.
proof fn lemma_none_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, r: int,
    e: int)
    requires
        turn_added(f0, f1, w0, w1, ys, r1, r),
        f0.is_prefix_of(f1) && f1.is_prefix_of(l.acts),
        l.acts.len() > 0 && l.acts.last() is Gone,
        born(l) < r,
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        drawn_before(l.acts.drop_last(), e, born(l)),
        tls(h, cfg, l, f0).2 is None,
        tls(h, cfg, l, f1).2 is Some,
    ensures
        false,
{
    lemma_failed_there(h, cfg, l, f1, e);
    lemma_failed_past(h, cfg, l, f1, f0, e);
    lemma_failed_same(h, cfg, l, f1, e);
    lemma_no_turn(h, cfg, l, f0, f1, w0, w1, ys, r1, r, e);
}

/// So a connection that was there when TLS failed did not fail on bytes read before it was born.
#[verifier::spinoff_prover]
proof fn lemma_not_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        born(ls[j]) == born(ts[j]),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        drawn_before(ls[j].acts.drop_last(), e, born(ls[j])),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        false,
{
    hide(server_ok_run);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    lemma_before_call(h, cfg, run, units, ls, m, c, j, x);
    lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
    assert(tls_fold(cfg.chains, l.tp, run[m + 1].slots[c].q.log).2 is Some && f1.is_prefix_of(l.acts)) by {
        reveal(viewed_tls);
    }
    lemma_unit_of(h, cfg, run, units, m);
    lemma_failing_call(cfg.chains, l.tp, run[m], units[m], run[m + 1], c);
    let (ys, r1) = lemma_turn_acts(h, cfg, run, units, ls, m, c, j, x);
    let r = draw_ix(run[m].hist);
    assert(born(l) < r) by {
        lemma_born_by(h, cfg, run, units, ts, m, c, j);
        lemma_drawn_after(h, cfg, run, units, m, born(ts[j]));
    }
    assert(tls(h, cfg, l, f0).2 is None) by {
        reveal(viewed_tls);
    }
    lemma_none_failed(h, cfg, l, f0, f1, led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts, ys, r1, r, e);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of the whole life of a connection to `x` that a handshake failed in its first datagram ended.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_tls_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_tls_born(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    lemma_same_born(ts[j], l);
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let e = choose|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e) && drawn_before(a, e, born(l));
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_tls_there(h, cfg, run, units, ls, m, i, c, j, x, a, a0, e);
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_who_back(h, cfg, run, units, m, m + 1, c);
        lemma_not_there(h, cfg, run, units, ts, ls, m, c, j, x, e);
    } else {
        lemma_born_server(h, cfg, run, units, ls, m, c, j, x, e);
        lemma_ended_acts(h, cfg, run, units, ts, ls, m, i, c, j, x, e);
    }
}

} // verus!
