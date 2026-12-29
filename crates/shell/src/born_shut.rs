//! `master::gone_ok` of a connection closed by the first packet of its first datagram (RFC 9000 §10.2: an endpoint enters the closing or
//! draining state at once, and keeps it for three PTOs). No slot stood before that datagram, so no other proof of the period covers it: the
//! server keeps what it made then. The client's max_ack_delay is taken to be the default, which is what the acts until the first one say.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_tls::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::heard::*;
use crate::home::*;
use crate::home_run::*;
use crate::home_rtt::{stayed, tps_as};
use crate::outs::lives_told;
use crate::slept::*;
use crate::wrote::*;
use crate::woven::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::timely::{no_end, opens_fine, tp_known};
use quic::api::recovery::{rtt_base, rtt_init};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The first act ended the connection: the server refused the packet, or one of its frames had to close it, or it was the client's close.
#[verifier::opaque]
pub open spec fn closed_in_first(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    a.len() > 0 && (a[0] is Refused || act_ends(h, cfg, a, 0) || last_close(frames_in(h, a.take(1))) is Some)
}

/// ... and no other ground of a drop is there. The client's max_ack_delay is the default.
#[verifier::opaque]
pub open spec fn closed_at_birth(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& closed_in_first(h, cfg, a)
    &&& mild_acts(a)
    &&& their_mad(tls(h, cfg, l, a).1) == 25_000
    &&& !token_came(h, a, at) && !was_reset(a) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
}

// =====================================================================================================================
// The first act
// =====================================================================================================================

/// `act_ends` of the first act is blind to loss recovery's part of it.
#[verifier::spinoff_prover]
proof fn lemma_ends_same(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() > 0 && b.len() > 0,
        blank(a[0]) == blank(b[0]),
        act_ends(h, cfg, a, 0),
    ensures
        act_ends(h, cfg, b, 0),
{
    assert(a.take(0) =~= Seq::<Act>::empty() && b.take(0) =~= Seq::<Act>::empty());
    let (x, y) = (a.take(1), b.take(1));
    assert(x =~= seq![a[0]] && y =~= seq![b[0]]);
    assert(x.drop_last() =~= Seq::<Act>::empty() && y.drop_last() =~= Seq::<Act>::empty());
    assert(first_scid(a) == first_scid(b));
    assert(frames_in(h, x) == frames_in(h, y)) by {
        reveal_with_fuel(frames_in, 2);
        reveal_with_fuel(time_of, 2);
    }
}

/// What the first act says of the end it brought is the same without loss recovery's part of it.
proof fn lemma_first_same(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() > 0 && b.len() > 0,
        blank(a[0]) == blank(b[0]),
        closed_in_first(h, cfg, a),
    ensures
        closed_in_first(h, cfg, b),
{
    reveal(closed_in_first);
    assert(a.take(1) =~= seq![a[0]] && b.take(1) =~= seq![b[0]]);
    if act_ends(h, cfg, a, 0) {
        lemma_ends_same(h, cfg, a, b);
    }
    if last_close(frames_in(h, a.take(1))) is Some {
        assert(a.take(1).drop_last() =~= Seq::<Act>::empty() && b.take(1).drop_last() =~= Seq::<Act>::empty());
        assert(frames_in(h, a.take(1)) == frames_in(h, b.take(1))) by {
            reveal_with_fuel(frames_in, 2);
            reveal_with_fuel(time_of, 2);
        }
    }
}

/// The frames of the first acts stay among those of all of them.
proof fn lemma_close_stays(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0,
        last_close(frames_in(h, a.take(1))) is Some,
    ensures
        last_close(frames_in(h, a)) is Some,
    decreases a.len(),
{
    if a.len() == 1 {
        assert(a.take(1) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(1) =~= a.take(1));
        lemma_close_stays(h, b);
        let more = match a.last() {
            Act::Opened { at, p, .. } => frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames),
            _ => Seq::empty(),
        };
        assert(frames_in(h, a) =~= frames_in(h, b) + more);
        lemma_close_more(frames_in(h, b), more);
    }
}

proof fn lemma_close_more(x: Seq<Fr>, y: Seq<Fr>)
    requires
        last_close(x) is Some,
    ensures
        last_close(x + y) is Some,
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        lemma_close_more(x, y.drop_last());
    }
}

/// Such a first act ends the connection.
proof fn lemma_first_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        closed_in_first(h, cfg, a),
    ensures
        ending(h, cfg, l, a.take(1)),
{
    reveal(closed_in_first);
    let x = a.take(1);
    assert(x[0] == a[0]);
    if a[0] is Refused {
        assert(x[0] is Refused);
        assert(must_end(h, cfg, l, x));
    } else if act_ends(h, cfg, a, 0) {
        assert(x.take(0) =~= a.take(0));
        assert(x.take(1) =~= a.take(1));
        assert(act_ends(h, cfg, x, 0));
        assert(must_end(h, cfg, l, x));
    } else {
        assert(closed_by_them(h, x));
    }
}

/// `end_at` of acts whose first ends the connection.
proof fn lemma_end_of_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        ending(h, cfg, l, a.take(1)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a.take(1)) + ended_for(h, cfg, l, a.take(1), false)),
    decreases a.len(),
{
    if a.len() == 1 {
        assert(a.take(1) =~= a);
        assert(a.drop_last() =~= Seq::<Act>::empty());
        assert(end_at(h, cfg, l, a.drop_last(), false) is None);
    } else {
        let b = a.drop_last();
        assert(b.take(1) =~= a.take(1));
        lemma_end_of_first(h, cfg, l, b);
    }
}

/// The period that the first act's end has, with no longer a max_ack_delay than the default, is no longer than three times `pto`.
proof fn lemma_first_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, pto: int)
    requires
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        homebody(h, a, x),
        pto >= rtt_base(rtt_init(), 25_000, PacketKind::OneRtt),
    ensures
        ended_for(h, cfg, l, a.take(1), false) <= 3 * pto,
{
    let b = a.take(1);
    assert(b =~= seq![a[0]]);
    assert(b.drop_last() =~= Seq::<Act>::empty());
    assert(tls(h, cfg, l, b).1 =~= Seq::<tls::flight::SpecTlsEvent>::empty()) by {
        reveal_with_fuel(tls, 2);
    }
    assert(their_mad(tls(h, cfg, l, b).1) == 25_000);
    assert(crate::born_rtt::unasking(pkts(h, b))) by {
        reveal_with_fuel(pkts, 2);
    }
    crate::born_rtt::lemma_mute_rtt(h, cfg, l, b, x);
    assert(current_path(h, cfg, l, b) == x) by {
        assert(homebody(h, b, x)) by {
            lemma_home_take(h, b, a, x);
        }
        lemma_home_path(h, cfg, l, b, x);
    }
    crate::gone_waited::lemma_three(h, cfg, l, b, x);
    if b.last() is Opened {
        crate::gone_tls::lemma_upto_low(h, cfg, l, b, b.last()->Opened_p.frames.len());
    }
}

// =====================================================================================================================
// The slot
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_open_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        tp_known(h, cfg, led_of(run, units, m).0.ls[j].tp),
    ensures
        no_end(h, cfg, led_of(run, units, m).0.ls[j], led_of(run, units, m).0.ls[j].acts),
        last_close(frames_in(h, led_of(run, units, m).0.ls[j].acts)) is None,
{
    let l = led_of(run, units, m).0.ls[j];
    crate::timely::lemma_opens_fine(h, cfg, run, units, m);
    assert(no_end(h, cfg, l, l.acts) && last_close(frames_in(h, l.acts)) is None) by {
        reveal(opens_fine);
    }
}

/// What an open connection's acts lack.
#[verifier::spinoff_prover]
proof fn lemma_open_fine(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        tp_known(h, cfg, led_of(run, units, m).0.ls[j].tp),
        crate::parted::wrote_on(led_of(run, units, m).0.ls[j], led_of(run, units, m).0.ls[j]),
    ensures
        !must_close(h, cfg, led_of(run, units, m).0.ls[j], led_of(run, units, m).0.ls[j].acts),
        last_close(frames_in(h, led_of(run, units, m).0.ls[j].acts)) is None,
{
    lemma_open_heard(h, cfg, run, units, m, c, j);
    reveal(no_end);
}

/// A first act that ended the connection is one that must close it, or the client's close.
#[verifier::spinoff_prover]
proof fn lemma_first_breaks(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        closed_in_first(h, cfg, a),
    ensures
        must_close(h, cfg, l, a) || last_close(frames_in(h, a)) is Some,
{
    reveal(closed_in_first);
    if a[0] is Refused {
        assert(must_end(h, cfg, l, a));
    } else if act_ends(h, cfg, a, 0) {
        assert(must_end(h, cfg, l, a));
    } else {
        lemma_close_stays(h, a);
    }
}

/// An open connection's acts have no such first act.
#[verifier::spinoff_prover]
proof fn lemma_open_not_closed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_view(h, cfg, led_of(run, units, m).0.ls[j]),
    ensures
        false,
{
    reveal(shut_view);
    let l = led_of(run, units, m).0.ls[j];
    lemma_wrote_own(h, cfg, run, units, m, j);
    lemma_open_fine(h, cfg, run, units, m, c, j);
    if closed_in_first(h, cfg, l.acts) {
        lemma_first_breaks(h, cfg, l, l.acts);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_wrote_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        crate::parted::wrote_on(led_of(run, units, m).0.ls[j], led_of(run, units, m).0.ls[j]),
{
    crate::parted::lemma_parted_upto(h, cfg, run, units, m);
    reveal(crate::parted::all_parted);
    crate::parted::lemma_parted_wrote(h, led_of(run, units, m).0.ls[j]);
}

#[verifier::spinoff_prover]
proof fn lemma_has_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
    ensures
        led_of(run, units, m).0.ls[j].acts.len() > 0,
{
    lemma_idled(h, cfg, run, units, m);
    reveal(idled_at);
}

proof fn lemma_first_nonempty(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>)
    requires
        closed_in_first(h, cfg, a),
    ensures
        a.len() > 0,
{
    reveal(closed_in_first);
}

/// The first act of the life at a view is the whole life's.
#[verifier::spinoff_prover]
proof fn lemma_first_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        closed_in_first(h, cfg, ls[j].acts),
    ensures
        closed_in_first(h, cfg, led_of(run, units, m).0.ls[j].acts),
        led_of(run, units, m).0.ls[j].tp == ls[j].tp,
{
    let l = led_of(run, units, m).0.ls[j];
    let f = whole_of(run, units, m)[j];
    lemma_view_of_acts(h, cfg, run, units, ls, m, c, j, x);
    assert(l.acts.len() > 0 && f.len() > 0) by {
        lemma_has_acts(h, cfg, run, units, m, c, j);
        lemma_strip_len(f);
        lemma_strip_len(l.acts);
    }
    assert(blank(l.acts[0]) == blank(ls[j].acts[0])) by {
        crate::gone_idle::lemma_strip_head(l.acts);
        crate::gone_idle::lemma_strip_head(f);
        assert(f[0] == ls[j].acts[0]);
    }
    lemma_first_same(h, cfg, ls[j].acts, l.acts);
    lemma_stayed_at(h, cfg, run, units, ls, m, units.len() as int, j, x);
}

#[verifier::spinoff_prover]
proof fn lemma_at_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= i < units.len(),
        0 <= m <= i,
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < ts.len(),
        ts[j].tp == ls[j].tp,
        ran_shut(h, cfg, run, units, ls, j, x),
        run[m].slots.contains_key(c),
        stays(run, c, m, i),
    ensures
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        shut_view(h, cfg, led_of(run, units, m).0.ls[j]),
{
    lemma_who_at(h, cfg, run, units, m, i, c, j);
    let w = led_of(run, units, m).0;
    reveal(ran_shut);
    lemma_first_at(h, cfg, run, units, ls, m, c, j, x);
    lemma_tp_of(h, cfg, ts, j);
    reveal(shut_view);
}

/// What a view says of the life that a slot leads, when the first act ended it: in one piece, the `exists` of `tp_known` with it.
#[verifier::opaque]
spec fn shut_view(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    closed_in_first(h, cfg, l.acts) && tp_known(h, cfg, l.tp)
}

/// The life a slot led at view `i` it led at the views since it was there.
#[verifier::spinoff_prover]
proof fn lemma_who_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= i < units.len(),
        stays(run, c, m, i),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
{
    lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_led_heard(h, cfg, run, units, m);
    reveal(world_ok);
}

/// What the whole run says of life `j`, in one piece: its quantifiers stay out of the queries that only pass it on.
#[verifier::opaque]
spec fn ran_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr) -> bool {
    &&& ls[j].acts == whole_of(run, units, units.len() as int)[j]
    &&& tps_as(led_of(run, units, units.len() as int).0, ls)
    &&& stayed(h, led_of(run, units, units.len() as int).0, j, x)
    &&& closed_in_first(h, cfg, ls[j].acts)
}


/// The server heard the parameters of each life of the run.
#[verifier::spinoff_prover]
proof fn lemma_tp_of(h: Seq<Ev>, cfg: SpecConfig, ts: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ts),
        0 <= j < ts.len(),
    ensures
        tp_known(h, cfg, ts[j].tp),
{
    crate::reasons::lemma_began(h, cfg, ts, j);
}

/// A slot open before the unit that ended its connection is there from it on.
proof fn lemma_stays_from(run: Seq<SpecServer>, m: int, i: int, c: ConnId)
    requires
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
    ensures
        stays(run, c, m, i),
        0 <= m <= i,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    assert(stays(run, c, m + 1, i));
    assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {}
}

/// The unit that ended such a connection made its slot: none that was open had such a first act.
#[verifier::spinoff_prover]
proof fn lemma_was_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < ts.len(),
        ts[j].tp == ls[j].tp,
        ran_shut(h, cfg, run, units, ls, j, x),
    ensures
        !run[m].slots.contains_key(c),
{
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, m, i, c);
        lemma_at_view(h, cfg, run, units, ts, ls, m, i, c, j, x);
        lemma_open_not_closed(h, cfg, run, units, m, c, j);
    }
}

/// The acts of a life whose state went have the same first act as those before that.
proof fn lemma_first_of_whole(h: Seq<Ev>, cfg: SpecConfig, b: Seq<Act>)
    requires
        b.len() > 1,
        closed_in_first(h, cfg, b.drop_last()),
    ensures
        closed_in_first(h, cfg, b),
{
    let a = b.drop_last();
    assert(a[0] == b[0]);
    lemma_first_same(h, cfg, a, b);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The unit that ended the connection, and the life its slot held after it.
#[verifier::spinoff_prover]
proof fn lemma_born_where(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        ends_unit(run, m, i, c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
{
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_led_heard(h, cfg, run, units, m + 1);
    reveal(world_ok);
    m
}

/// What `closed_at_birth` says of the whole life.
#[verifier::spinoff_prover]
proof fn lemma_born_grounds(h: Seq<Ev>, cfg: SpecConfig, t: Life, l: Life)
    requires
        same_life(t, l),
        l.acts.len() > 0 && l.acts.last() is Gone,
        closed_at_birth(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at),
    ensures
        t.tp == l.tp,
        closed_in_first(h, cfg, l.acts),
        mild_acts(l.acts.drop_last()),
        their_mad(tls(h, cfg, l, l.acts.drop_last()).1) == 25_000,
        l.acts.len() > 1,
{
    let a = l.acts.drop_last();
    assert(t.tp == l.tp) by {
        reveal(same_life);
    }
    reveal(closed_at_birth);
    lemma_first_nonempty(h, cfg, a);
    lemma_first_of_whole(h, cfg, l.acts);
}

/// What `lift_from` says of the drop.
#[verifier::spinoff_prover]
proof fn lemma_lift_parts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
    ensures
        ({
            let (a, a0) = (ls[j].acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
            &&& run_told(h, cfg, run, units, ts) && server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
            &&& lives_told(h, cfg, ts)
            &&& stayed(h, led_of(run, units, units.len() as int).0, j, x)
            &&& strip(a) == strip(a0) && starts(a) && starts(a0)
            &&& 0 <= i < units.len() && run[i].slots.contains_key(c)
            &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed
            &&& 0 <= j < led_of(run, units, i).0.ls.len()
        }),
{
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_told(h, cfg, ts)) by {
        reveal(run_told);
    }
    assert(0 <= j < led_of(run, units, i).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
}

/// The unit `m` that ended it, which made its slot.
#[verifier::spinoff_prover]
proof fn lemma_born_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId) -> (m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_at_birth(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        ({
            let (l, a, a0) = (ls[j], ls[j].acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
            &&& server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
            &&& 0 <= i < units.len()
            &&& ends_unit(run, m, i, c)
            &&& !run[m].slots.contains_key(c) && run[i].slots.contains_key(c)
            &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
            &&& 0 <= j < led_of(run, units, i).0.ls.len()
            &&& 0 <= j < led_of(run, units, m + 1).0.ls.len()
            &&& stayed(h, led_of(run, units, units.len() as int).0, j, x)
            &&& strip(a) == strip(a0) && starts(a) && starts(a0)
            &&& mild_acts(a) && their_mad(tls(h, cfg, l, a).1) == 25_000
            &&& l.acts.len() > 1
        }),
{
    let l = ls[j];
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    lemma_lift_parts(h, cfg, run, units, ts, ls, j, x, i, c);
    let m = lemma_born_where(h, cfg, run, units, i, c, j);
    lemma_born_grounds(h, cfg, ts[j], ls[j]);
    assert(ran_shut(h, cfg, run, units, ls, j, x)) by {
        reveal(ran_shut);
    }
    lemma_was_born(h, cfg, run, units, ts, ls, m, i, c, j, x);
    m
}

/// ... the slot `c` of which went in unit `i`.
#[verifier::spinoff_prover]
proof fn lemma_gone_born_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_at_birth(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let m = lemma_born_unit(h, cfg, run, units, ts, ls, j, x, i, c);
    let (a, a0) = (ls[j].acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    lemma_born_side(h, cfg, run, units, ls, m, i, c, j, x, a, a0);
    lemma_born_acts_side(h, cfg, run, units, ts, ls, m, i, c, j, x);
}

/// Of the whole life of a connection to `x` that its first packet closed: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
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
        closed_at_birth(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_gone_born_at(h, cfg, run, units, ts, ls, j, x, i, c);
}

/// The server's side of that end: its probe timeout, and its period.
#[verifier::spinoff_prover]
proof fn lemma_born_side(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr,
    a: Seq<Act>, a0: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        a == ls[j].acts.drop_last(),
        a0 == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(a0),
        starts(a) && starts(a0),
        mild_acts(a),
        their_mad(tls(h, cfg, ls[j], a).1) == 25_000,
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt_init(), 25_000, PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
        ({
            let f = whole_of(run, units, m + 1)[j];
            &&& f.len() > 0 && f.is_prefix_of(ls[j].acts)
            &&& time_of(h, f) == run[m + 1].last_now
        }),
{
    let l = ls[j];
    assert(run[m + 1].slots.contains_key(c));
    lemma_viewed(h, cfg, run, units, ls, i, c, j, x);
    lemma_viewed(h, cfg, run, units, ls, m + 1, c, j, x);
    lemma_shut_log(h, cfg, run, units, m + 1, i, c);
    let f = whole_of(run, units, m + 1)[j];
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, a) && f.is_prefix_of(l.acts) && time_of(h, f) == run[m + 1].last_now) by {
        reveal(crate::gone_tls::viewed_tls);
        let fi = whole_of(run, units, i)[j];
        lemma_blind_tls(h, cfg, l, l, a);
        lemma_blind_tls(h, cfg, l, l, a0);
        lemma_blind_tls(h, cfg, l, l, fi);
        lemma_blind_tls(h, cfg, l, l, f);
    }
    lemma_mild_gone(l.acts);
    lemma_newborn(h, cfg, run, units, ls, m, c, j);
    assert(f.len() > 0) by {
        lemma_has_acts(h, cfg, run, units, m + 1, c, j);
        lemma_view_of_acts(h, cfg, run, units, ls, m + 1, c, j, x);
        lemma_strip_len(f);
        lemma_strip_len(led_of(run, units, m + 1).0.ls[j].acts);
    }
}

/// ... and what the acts say of the time it took.
#[verifier::spinoff_prover]
proof fn lemma_born_acts_side(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int,
    x: Addr)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 1,
        closed_at_birth(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt_init(), 25_000, PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
        ({
            let f = whole_of(run, units, m + 1)[j];
            &&& f.len() > 0 && f.is_prefix_of(ls[j].acts)
            &&& time_of(h, f) == run[m + 1].last_now
        }),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(closed_at_birth);
    let l = ls[j];
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec() as int;
    lemma_ended_time(h, cfg, run, units, ts, ls, m, i, c, j, x);
    assert(f =~= l.acts.take(f.len() as int));
    crate::gone_idle::lemma_time_on(h, l, 1, f.len() as int);
    assert(a.take(1) =~= l.acts.take(1));
    assert(homebody(h, a, x) && (a[0] is Opened || a[0] is Refused)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < a.len() implies home_act(h, #[trigger] a[v], x) by {
            assert(a[v] == l.acts[v]);
        }
        assert(a[0] == l.acts[0]);
    }
    lemma_first_ends(h, cfg, l, a);
    lemma_first_period(h, cfg, l, a, x, pto);
    lemma_end_of_first(h, cfg, l, a);
}

} // verus!
