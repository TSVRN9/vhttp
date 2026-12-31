//! `master::received_ok` over the lives, of the datagram a connection begins with: each Initial packet of it that opens under the client's first Initial
//! keys, the only ones there are then, is an act of the life, or the acts and the datagram show why not. Of the history alone, as `heard_out.rs` is, which
//! has the later datagrams. `quictls::api_spec::qs_first` has the same of the connection.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::closing_frame::took;
use crate::exact::*;
use crate::excused_run::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_rtt::{lemma_born_acts, lemma_born_is};
use crate::home_unit::acts_as;
use crate::lives::*;
use crate::master::opened::*;
use crate::master::*;
use crate::met_run::{act_since, lemma_entered_act};
use crate::outs::*;
use crate::record::*;
use crate::taken::{lemma_added, lemma_prefix};
use crate::theorem::*;
use crate::why_run::{first_rx, led_ok};
use crate::whys::{lemma_act_got, lemma_places_len, rx_same_pkts};
use crate::wrote::*;
use quic::api_spec::conn_view::RxPkt;
use quic::api_spec::refusals::refused_for;
use quic::datagram::{SpecOutDatagram, SpecPlain};
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_first::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::cids::initial_od;
use quictls::glue::TlsCall;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// The first `e` acts of life `l` are what the server did with the datagram `h[at]`, before anything else.
pub open spec fn birth_acts(l: Life, at: int, e: int) -> bool {
    &&& 0 < e <= l.acts.len()
    &&& forall|i: int| 0 <= i < e ==> !((#[trigger] l.acts[i]) is Sent) && !(l.acts[i] is Tick) && (l.acts[i] matches Act::Opened { at: b, .. } ==> b == at)
        && (l.acts[i] matches Act::Refused { at: b, .. } ==> b == at)
}

/// The first `x` acts of `l` opened of the datagram `d` only what lies in front of `off`.
pub open spec fn first_turn(l: Life, d: Seq<u8>, off: nat, x: int) -> bool {
    forall|i: int| 0 <= i < x ==> ((#[trigger] l.acts[i]) matches Act::Opened { p, .. } ==> first_front(d, off, p))
}

/// Of the first `e` acts of `l`, those before act `x` opened packets that lie in front of `off`, and those from `x` on none that does.
pub open spec fn cut_places(l: Life, x: int, e: int, off: nat) -> bool {
    &&& forall|i: int| 0 <= i < x ==> ((#[trigger] l.acts[i]) matches Act::Opened { off: o, .. } ==> o < off)
    &&& forall|i: int| x <= i < e ==> ((#[trigger] l.acts[i]) matches Act::Opened { off: o, .. } ==> off <= o)
}

/// Why the packet `p` at `off` of `d` is no act: it is to another connection ID than the first (RFC 9000 §12.2), or from another (§7.2); it is in error
/// (`bad`), and so is one behind it; or when its turn came its number was opened already (§12.3), or the record of numbers had no room for it (§13.2.3).
/// At that turn the datagram's acts divide by where their packets lie (`cut_places`).
pub open spec fn first_reason(h: Seq<Ev>, l: Life, d: Seq<u8>, e: int, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| p.dcid != l.odcid
    ||| p.scid != first_scid(l.acts)
    ||| exists|x: int| 0 <= x <= e && #[trigger] first_turn(l, d, off, x) && (was_opened(l.acts.take(x), PacketKind::Initial, p.pn) || full_record(
        h,
        l.acts.take(x),
        PacketKind::Initial,
        p.pn,
    )) && cut_places(l, x, e, off)
}

/// Each packet of the datagram `h[at]` that began life `l`, an Initial to the ID the life has for the client's first choice: an act, or a reason why not; or what it brought ended the
/// connection at once (`was_over`).
#[verifier::opaque]
pub open spec fn first_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int) -> bool {
    initial_od(ev_data(h[at])) == Some(l.odcid) && exists|e: int| #[trigger] birth_acts(l, at, e) && crate::later::rest_quiet(h, l, at, e) && (over_moved(h, cfg, l, y, e, at + 1) && had_by(l, at + 1, e) || forall|off: nat, p: SpecPlain, bad: bool| #[trigger]
        first_shows(ev_data(h[at]), off, p, bad) ==> !bad && act_since(l, 0, e as nat, at, p) || first_reason(h, l, ev_data(h[at]), e, off, p, bad))
}

/// Every connection's; and the history starts with `Start`, so no connection begins with its first event.
#[verifier::opaque]
pub open spec fn all_first_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    h.len() > 0 && h[0] is Start && forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(ls[j]) == at ==> first_heard(
        h,
        cfg,
        ls[j],
        ms[j],
        at,
    )
}

// ---- the acts ------------------------------------------------------------------------------------------------------------

/// What a log's entries are as acts.
proof fn lemma_log_kind(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        rx_acts(log_acts(log, n, k, at, r, m), at),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_kind(log, n, k - 1, at, r, m);
    }
}

/// So the acts of the unit are the datagram's.
proof fn lemma_birth(m: Life, z: Life, log: Seq<TlsCall>, at: int, r: int, ss: Seq<Act>)
    requires
        m.acts == log_acts(log, 1, log.len() as int, at, r, 0) + ss,
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
        m.acts.is_prefix_of(z.acts),
        m.acts.len() > 0,
    ensures
        birth_acts(z, at, m.acts.len() as int),
{
    let xs = log_acts(log, 1, log.len() as int, at, r, 0);
    lemma_log_kind(log, 1, log.len() as int, at, r, 0);
    assert forall|i: int| 0 <= i < m.acts.len() implies !((#[trigger] z.acts[i]) is Sent) && !(z.acts[i] is Tick) && (z.acts[i] matches Act::Opened { at: b, .. } ==> b
        == at) && (z.acts[i] matches Act::Refused { at: b, .. } ==> b == at) by {
        assert(z.acts[i] == m.acts[i]);
        if i < xs.len() {
            assert(m.acts[i] == xs[i]);
        } else {
            assert(m.acts[i] == ss[i - xs.len()]);
        }
    }
}

/// Acts that sent nothing.
proof fn lemma_no_sents(a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        sents(a) == Seq::<Seq<quic::datagram::SpecOutPacket>>::empty(),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() - 1 implies !((#[trigger] a.drop_last()[i]) is Sent) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_no_sents(a.drop_last());
        assert(!(a[a.len() - 1] is Sent));
    }
}

/// A packet that the log took is an act.
proof fn lemma_first_act(m: Life, z: Life, log: Seq<TlsCall>, at: int, r: int, ss: Seq<Act>, p: SpecPlain)
    requires
        m.acts == log_acts(log, 1, log.len() as int, at, r, 0) + ss,
        m.acts.is_prefix_of(z.acts),
        log.len() > 0 && log[0] is Born,
        got_pkts(log).contains(p),
    ensures
        act_since(z, 0, m.acts.len(), at, p),
{
    let l = Life { acts: Seq::empty(), ..m };
    let a = log.take(1);
    assert(a.drop_last() =~= Seq::<TlsCall>::empty());
    assert(got_pkts(a.drop_last()) =~= Seq::<SpecPlain>::empty());
    assert(got_pkts(a) =~= Seq::<SpecPlain>::empty());
    assert(got_pkts(log).skip(0) =~= got_pkts(log));
    let xs = heard_more(l, a, log, at, r);
    assert(l.acts + xs =~= xs);
    assert(xs.is_prefix_of(m.acts));
    lemma_entered_act(l, a, log, m, z, at, r, p);
}

/// More acts took no fewer packets.
proof fn lemma_got_mono(h: Seq<Ev>, b: Seq<Act>, x: int, y: int)
    requires
        0 <= x <= y <= b.len(),
    ensures
        got_pkts(raw(h, b.take(x))).len() <= got_pkts(raw(h, b.take(y))).len(),
    decreases y,
{
    if x < y {
        lemma_got_mono(h, b, x, y - 1);
        let c = b.take(y);
        assert(c.drop_last() =~= b.take(y - 1));
        assert(raw(h, c).drop_last() =~= raw(h, c.drop_last()));
    }
}

/// Where the packets of the acts lie, by the log's places: the first `n` in front of `off`, the rest not.
proof fn lemma_cut_places(h: Seq<Ev>, m: Seq<Act>, z: Life, x: int, off: nat, places: Seq<nat>, n: int)
    requires
        m.is_prefix_of(z.acts),
        0 <= x <= m.len(),
        got_places(raw(h, m)) == places,
        got_pkts(raw(h, m.take(x))).len() == n,
        forall|g: int| 0 <= g < n ==> #[trigger] places[g] < off,
        forall|g: int| n <= g < places.len() ==> off <= #[trigger] places[g],
    ensures
        cut_places(z, x, m.len() as int, off),
{
    let e = m.len() as int;
    assert(m.take(e) =~= m);
    assert forall|i: int| 0 <= i < x implies ((#[trigger] z.acts[i]) matches Act::Opened { off: o, .. } ==> o < off) by {
        assert(z.acts[i] == m[i]);
        if m[i] is Opened {
            lemma_act_got(h, m, i, x);
            lemma_act_got(h, m, i, e);
            let g = got_pkts(raw(h, m.take(i))).len() as int;
            assert(g < n);
            assert(places[g] < off);
        }
    }
    assert forall|i: int| x <= i < e implies ((#[trigger] z.acts[i]) matches Act::Opened { off: o, .. } ==> off <= o) by {
        assert(z.acts[i] == m[i]);
        if m[i] is Opened {
            lemma_act_got(h, m, i, e);
            lemma_got_mono(h, m, x, i);
            lemma_places_len(raw(h, m));
            let g = got_pkts(raw(h, m.take(i))).len() as int;
            assert(n <= g < places.len());
            assert(off <= places[g]);
        }
    }
}

/// The acts done when the turn of a packet came whose number was refused.
proof fn lemma_first_cut(h: Seq<Ev>, m: Life, z: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, pn: u64, rx: Seq<RxPkt>) -> (x: int)
    requires
        took(h, m.acts, q.h3s.conn.rx_log),
        rx_same_pkts(q),
        m.acts.is_prefix_of(z.acts),
        forall|i: int| 0 <= i < m.acts.len() ==> !((#[trigger] m.acts[i]) is Sent),
        first_refused(q.log, d, off, pn, rx),
        got_places(raw(h, m.acts)) == got_places(q.log),
    ensures
        0 <= x <= m.acts.len(),
        cut_places(z, x, m.acts.len() as int, off),
        first_turn(z, d, off, x),
        was_opened(z.acts.take(x), PacketKind::Initial, pn) || full_record(h, z.acts.take(x), PacketKind::Initial, pn),
{
    reveal(first_refused);
    let f = |x: RxPkt| x.p;
    let r0 = q.h3s.conn.rx_log;
    assert(rx.map_values(f).is_prefix_of(r0.map_values(f)));
    let n = rx.len() as int;
    let x = lemma_acts_cut(h, m.acts, r0, n);
    let a = m.acts.take(x);
    assert(r0.take(n).map_values(f) =~= rx.map_values(f)) by {
        assert forall|i: int| 0 <= i < n implies r0[i].p == rx[i].p by {
            assert(rx.map_values(f)[i] == r0.map_values(f)[i]);
        }
    }
    assert(took(h, a, rx));
    assert(got_pkts(raw(h, a)).len() == rx.len());
    lemma_cut_places(h, m.acts, z, x, off, got_places(q.log), rx.len() as int);
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
        assert(a[i] == m.acts[i]);
    }
    lemma_no_sents(a);
    assert(sent_as(a, Seq::empty())) by {
        assert(Seq::<SpecOutDatagram>::empty().map_values(|d: SpecOutDatagram| d.packets) =~= Seq::empty());
    }
    lemma_refused_acts(h, a, rx, Seq::empty(), PacketKind::Initial, pn);
    assert(z.acts.take(x) =~= a);
    assert forall|i: int| 0 <= i < x implies ((#[trigger] z.acts[i]) matches Act::Opened { p, .. } ==> first_front(d, off, p)) by {
        if z.acts[i] is Opened {
            assert(a[i] == z.acts[i]);
            lemma_act_got(h, a, i, x);
            assert(a.take(x) =~= a);
            let g = got_pkts(crate::heard::raw(h, a.take(i))).len() as int;
            assert(rx.map_values(f)[g] == rx[g].p);
            assert(first_front(d, off, rx[g].p));
        }
    }
    x
}

/// The connection's reason is the life's.
proof fn lemma_first_reason(h: Seq<Ev>, m: Life, z: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool)
    requires
        took(h, m.acts, q.h3s.conn.rx_log),
        rx_same_pkts(q),
        m.acts.is_prefix_of(z.acts),
        forall|i: int| 0 <= i < m.acts.len() ==> !((#[trigger] m.acts[i]) is Sent),
        initial_od(d) == Some(z.odcid),
        first_scid(z.acts) == scid_of(q.log),
        first_why(q.log, d, off, p, bad),
        got_places(raw(h, m.acts)) == got_places(q.log),
    ensures
        first_reason(h, z, d, m.acts.len() as int, off, p, bad),
{
    if initial_od(d) == Some(p.dcid) && p.scid == scid_of(q.log) {
        let y = off;
        let rx = choose|rx: Seq<RxPkt>| #[trigger] first_refused(q.log, d, y, p.pn, rx);
        let x = lemma_first_cut(h, m, z, q, d, y, p.pn, rx);
        assert(first_turn(z, d, y, x));
    }
}

// ---- the unit ------------------------------------------------------------------------------------------------------------

/// What the unit says of the connection it made, `q`, and of its life `m`, which is `z` in the end.
#[verifier::opaque]
spec fn begun_here(h: Seq<Ev>, q: SpecQuicServer, m: Life, z: Life, d: Seq<u8>, at: int, r: int, ss: Seq<Act>) -> bool {
    &&& m.acts == log_acts(q.log, 1, q.log.len() as int, at, r, 0) + ss
    &&& forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v])
    &&& m.acts.is_prefix_of(z.acts) && m.acts.len() > 0
    &&& z.odcid == m.odcid && initial_od(d) == Some(m.odcid)
    &&& first_told(q, d)
}

/// The packets of the datagram.
proof fn lemma_first_packets(h: Seq<Ev>, cfg: SpecConfig, s: SpecSlot, m: Life, z: Life, d: Seq<u8>, at: int, r: int, ss: Seq<Act>)
    requires
        begun_here(h, s.q, m, z, d, at, r, ss),
        view_known(h, cfg, m, s),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) ==> !bad && act_since(z, 0, m.acts.len(), at, p) || first_reason(h, z, d, m.acts.len() as int, off, p, bad),
{
    let q = s.q;
    reveal(begun_here);
    lemma_birth(m, m, q.log, at, r, ss);
    assert(slot_told(h, cfg, m, q) && q.log.len() > 1 && q.log[0] is Born) by {
        reveal(view_known);
        reveal(first_rx);
    }
    assert(took(h, m.acts, q.h3s.conn.rx_log) && rx_same_pkts(q) && got_places(raw(h, m.acts)) == got_places(q.log)) by {
        reveal(view_known);
        lemma_took_told(h, cfg, m, q);
    }
    assert(first_scid(z.acts) == scid_of(q.log)) by {
        reveal(view_known);
        lemma_first_scid(h, cfg, m, q);
        assert(z.acts[0] == m.acts[0]);
    }
    assert forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) implies !bad && act_since(z, 0, m.acts.len(), at, p) || first_reason(
        h, z, d, m.acts.len() as int, off, p, bad) by {
        assert(first_ok(q.log, d, off, p, bad)) by {
            reveal(first_told);
        }
        if !bad && got_pkts(q.log).contains(p) {
            lemma_first_act(m, z, q.log, at, r, ss, p);
        } else {
            lemma_first_reason(h, m, z, q, d, off, p, bad);
        }
    }
}

/// The client's connection ID that the acts say is the log's.
proof fn lemma_first_scid(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        led_ok(l, q),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        first_scid(l.acts) == scid_of(q.log),
{
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    reveal(first_rx);
    assert(kept(raw1(h, l.acts[0]))) by {
        reveal(told_by);
        reveal(acts_in);
    }
    crate::tls_judged::lemma_scid_first(h, l.acts, q.log);
}

/// The unit that made the slot.
#[verifier::spinoff_prover]
proof fn lemma_begun_here(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, c: ConnId, z: Life) -> (ss: Seq<Act>)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        ({
            let w2 = led_next(old, u, new, at, r).0;
            w2.who[c] < w2.ls.len() && life_grows(w2.ls[w2.who[c]], z) && w2.ls[w2.who[c]].acts.len() > 0
        }),
    ensures
        ({
            let w2 = led_next(old, u, new, at, r).0;
            u is Datagram && begun_here(h, new.slots[c].q, w2.ls[w2.who[c]], z, u->Datagram_d, old.hist.len() as int, draw_ix(old.hist), ss)
        }),
{
    let w = r.0;
    let w2 = led_next(old, u, new, at, r).0;
    let q = new.slots[c].q;
    assert(acts_as(w2, acts_next(old, u, new, w)) && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).odcid == acts_next(old, u, new, w).ls[j].odcid) by {
        reveal(led_next);
    }
    let ss = lemma_born_acts(old, u, new, w, w2, c);
    lemma_born_is(old, u, new, w, c);
    crate::h3_told::lemma_moved(old, u, new, w);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    assert(d.len() <= MAX_RECV);
    lemma_first_told(d, 0, now, rk, tp, q, ev);
    assert(initial_od(d) is Some) by {
        lemma_od_there(d, now, rk, tp, q, ev);
    }
    let j = w2.who[c];
    let v = moved_next(old, u, new, w);
    assert(v.ls[j] == life_of(q, d, old.hist.len() as int, draw_ix(old.hist)));
    reveal(begun_here);
    ss
}

proof fn lemma_od_there(d: Seq<u8>, now: u64, r: quictls::api_spec::qs_view::SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<quic::h3s_event::AppEvent>)
    requires
        quictls::api_spec::qs_step::accepted_ok(d, 0, now, r, tp, Some(q), ev),
    ensures
        initial_od(d) is Some,
{
    reveal(quictls::api_spec::qs_step::accepted_ok);
    reveal(quictls::api_spec::qs_heard::born_by);
}

// ---- the run ---------------------------------------------------------------------------------------------------------------

/// A life that a unit added is that of the slot it made.
#[verifier::spinoff_prover]
proof fn lemma_who_new(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int) -> (c: ConnId)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, at, r).0),
        sends_new(old, new, r.0, led_next(old, u, new, at, r).0),
        r.0.ls.len() <= j < led_next(old, u, new, at, r).0.ls.len(),
    ensures
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        led_next(old, u, new, at, r).0.who.contains_key(c) && led_next(old, u, new, at, r).0.who[c] == j,
{
    let w = r.0;
    let w2 = led_next(old, u, new, at, r).0;
    let c = new_slot(old, new);
    assert(w2.who.contains_key(c) && w2.who[c] == j) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
        reveal(moved_next);
    }
    assert(!w.who.contains_key(c));
    assert(!old.slots.dom().contains(c)) by {
        assert(!w.who.dom().contains(c));
    }
    assert(new.slots.dom().contains(c)) by {
        assert(w2.who.dom().contains(c));
    }
    c
}

/// Where the life came in.
#[verifier::spinoff_prover]
proof fn lemma_came_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        run[k].hist.len() <= at < run[k + 1].hist.len(),
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        ls[j].acts[0] is Opened || ls[j].acts[0] is Refused,
        born(ls[j]) == at,
    ensures
        led_of(run, units, k).0.ls.len() <= j < led_of(run, units, k + 1).0.ls.len(),
        life_grows(led_of(run, units, k + 1).0.ls[j], ls[j]),
        led_of(run, units, k + 1).0.ls[j].acts.len() > 0,
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    crate::named::lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    crate::named::lemma_later(h, cfg, run, units, k, k + 1);
    reveal(crate::named::later);
    if j < w.ls.len() {
        let l = w.ls[j];
        assert(life_grows(l, ls[j]));
        assert(l.acts.len() > 0 && l.acts[0] == ls[j].acts[0]) by {
            crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
        }
        assert(owns(run[k].hist, w.owner, l, j));
        assert(takes(l.acts[0], at));
        assert(false);
    }
    if j >= w2.ls.len() {
        assert(run[k + 1].hist.len() <= born(ls[j]));
        assert(false);
    }
}

/// ... and after it nothing opens it again.
#[verifier::spinoff_prover]
proof fn lemma_one_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, e: int)
    requires
        run_told(h, cfg, run, units, ls),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::fair::one_opener_a_turn(units),
        0 <= k < units.len(),
        units[k] is Datagram,
        0 <= at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        j < ls.len(),
        e == led_of(run, units, k + 1).0.ls[j].acts.len(),
        born(ls[j]) == at,
        crate::lives::ticks_ok(h, ls[j]),
    ensures
        crate::later::rest_quiet(h, ls[j], at, e),
{
    assert(forall|i: int| 0 <= i < ls.len() ==> crate::heard::acts_heard(h, cfg, #[trigger] ls[i])) by {
        reveal(run_told);
    }
    crate::later::lemma_opens_later(h, cfg, run, units, ls, k, j, at);
    crate::later::lemma_rest_quiet(h, ls[j], at, e);
}

/// What a connection begun and still open was told of its first datagram.
#[verifier::spinoff_prover]
proof fn lemma_one_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: Life, z: Life, d: Seq<u8>, at: int, r: int, ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        ({
            let w = led_of(run, units, k + 1).0;
            w.ls[w.who[c]] == m
        }),
        begun_here(h, run[k + 1].slots[c].q, m, z, d, at, r, ss),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) ==> !bad && act_since(z, 0, m.acts.len(), at, p) || first_reason(h, z, d, m.acts.len() as int, off, p, bad),
{
    hide(server_ok_run);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k + 1);
    crate::amps_named::lemma_view_hist(h, cfg, run, units, k + 1);
    lemma_view_known(h, cfg, run, units, k + 1, c);
    lemma_first_packets(h, cfg, run[k + 1].slots[c], m, z, d, at, r, ss);
}

/// What a first datagram brought ended the connection at once.
#[verifier::spinoff_prover]
proof fn lemma_first_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        0 <= j < ls.len(),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == j,
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[k + 1].hist.len() == at + 1,
        run_ok(h, cfg, run, units),
        crate::lives::ticks_ok(h, ls[j]),
    ensures
        ({
            let e = led_of(run, units, k + 1).0.ls[j].acts.len() as int;
            over_moved(h, cfg, ls[j], whole(run, units, ls)[j], e, at + 1) && had_by(ls[j], at + 1, e)
        }),
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k + 1).0;
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k + 1, c, j);
    assert(had_by(ls[j], at + 1, w2.ls[j].acts.len() as int)) by {
        crate::named::lemma_later(h, cfg, run, units, k + 1, units.len() as int);
        crate::wrote::lemma_led_step(h, cfg, run, units, k);
        reveal(lives_are);
        crate::tokens_here::lemma_had(run[k + 1], w2, h, ls, j);
    }
}

/// Of one connection.
#[verifier::spinoff_prover]
proof fn lemma_one_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        born(ls[j]) == at,
        crate::lives::ticks_ok(h, ls[j]),
        crate::fair::one_opener_a_turn(units),
    ensures
        first_heard(h, cfg, ls[j], whole(run, units, ls)[j], at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (old, u, new, r) = (run[k], units[k], run[k + 1], led_of(run, units, k));
    lemma_came_in(h, cfg, run, units, ls, k, j, at);
    lemma_led_step(h, cfg, run, units, k);
    let w2 = led_of(run, units, k + 1).0;
    let p = place_of(run, units, k);
    assert(w2 == led_next(old, u, new, p, r).0);
    let c = lemma_who_new(old, u, new, p, r, j);
    let ss = lemma_begun_here(h, old, u, new, p, r, c, ls[j]);
    let (m, z) = (w2.ls[j], ls[j]);
    let e = m.acts.len() as int;
    assert(birth_acts(z, at, e)) by {
        reveal(begun_here);
        lemma_birth(m, z, new.slots[c].q.log, at, draw_ix(old.hist), ss);
    }
    assert(ev_data(h[at]) == u->Datagram_d) by {
        assert(crate::taken::took(old, u, new, ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])));
    }
    assert(initial_od(u->Datagram_d) == Some(z.odcid)) by {
        reveal(begun_here);
    }
    assert(at < run[k + 1].hist.len()) by {
        lemma_born_is(old, u, new, r.0, c);
    }
    lemma_one_quiet(h, cfg, run, units, ls, k, j, at, e);
    reveal(first_heard);
    if !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) {
        assert(new.hist.len() == at + 1) by {
            lemma_born_is(old, u, new, r.0, c);
        }
        lemma_first_over(h, cfg, run, units, ls, k, c, j, at);
        return;
    }
    lemma_one_open(h, cfg, run, units, k, c, m, z, u->Datagram_d, at, draw_ix(old.hist), ss);
}

/// Every one.
pub proof fn lemma_all_first_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> crate::lives::ticks_ok(h, #[trigger] ls[j]),
        crate::fair::one_opener_a_turn(units),
    ensures
        all_first_heard(h, cfg, ls, whole(run, units, ls)),
{
    reveal(all_first_heard);
    crate::lifted::lemma_started(h, cfg, run, units);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(ls[j]) == at implies first_heard(
        h,
        cfg,
        ls[j],
        whole(run, units, ls)[j],
        at,
    ) by {
        lemma_one_first(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
