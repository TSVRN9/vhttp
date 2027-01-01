//! `master::gone_ok` of a connection whose close was held back (`gone_held`), where the client sent more after the packet that brought the reason
//! to close, its address still unproved: the server waited again after the last of those datagrams, and the clock read that ended the wait found
//! the limit of RFC 9000 §8.1 with no room for the CONNECTION_CLOSE still. A server that waits has no Closed connection (`requests::at_rest`), so
//! its connection was open, or held back, or had an end that the acts would show.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_held::*;
use crate::gone_pn::numbers_out;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::slept::*;
use crate::blind_gone::lemma_blind_closed;
use quic::frame::SpecFrame;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::path_heard::tr;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The server read the clock at the end of a wait, by act `Tick` of `a`, and from the address `x` no datagram of the client's came after that
/// read, as of the last clock read; and they are not more than a counter holds.
pub open spec fn slept_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, x: Addr) -> bool {
    &&& a.contains(Act::Tick { at: k })
    &&& h[k] matches Ev::Clock { slept: Some(_), .. }
    &&& last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= bytes_from(h, cfg, l, k as nat, x)
        && bytes_from(h, cfg, l, k as nat, x) <= u64::MAX / 4
}

/// A close of ours that the limit of §8.1 held back from a client of unvalidated address, the server having waited after the client's last
/// datagram: `gone_held::closed_held` without its asking that the client sent nothing after the packet's datagram.
pub open spec fn woken_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& unsent_at(h, cfg, l, a, at, s)
    &&& forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x) && exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x)
}

pub open spec fn closed_woken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] woken_close_at(h, cfg, l, a, at, s)
}

// =====================================================================================================================
// The slot of a life
// =====================================================================================================================

/// The slot that leads life `j` at view `i` led it at each earlier view that had the life.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        run[i].slots.contains_key(c),
        0 <= j < led_of(run, units, p).0.ls.len(),
    ensures
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        stays(run, c, p, i),
    decreases i - p,
{
    hide(server_ok_run);
    if p < i {
        let q = p + 1;
        crate::waited_lives::lemma_life_kept(h, cfg, run, units, p, q, j);
        lemma_slot_before(h, cfg, run, units, q, i, c, j);
        assert(run[q].slots.contains_key(c)) by {
            assert(stays(run, c, q, i));
        }
        lemma_slot_step(h, cfg, run, units, p, c, j);
        assert forall|m: int| p <= m <= i implies (#[trigger] run[m]).slots.contains_key(c) by {
            if m > p {
                assert(stays(run, c, q, i));
            }
        }
    } else {
        assert forall|m: int| p <= m <= i implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p < units.len(),
        led_of(run, units, p + 1).0.who.contains_key(c) && led_of(run, units, p + 1).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
    ensures
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        run[p].slots.contains_key(c),
{
    hide(server_ok_run);
    crate::wrote::lemma_led_step(h, cfg, run, units, p);
    let w = led_of(run, units, p).0;
    assert(world_ok(run[p], w));
    crate::never_out::lemma_who_back(run[p], units[p], run[p + 1], place_of(run, units, p), led_of(run, units, p), j, c);
    assert(w.who.dom().contains(c));
}

// =====================================================================================================================
// The view that found the close held back
// =====================================================================================================================

/// The close did not fit: view `q` found the slot held back and has seen the history up to `n`, after which the client sent nothing as of the
/// last clock read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, q: int, i: int, c: ConnId,
    j: int, x: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= q < units.len(),
        0 <= i <= units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= n <= run[q].hist.len(),
        last_tick(ls[j].acts.drop_last()) matches Some(t) && bytes_from(h, cfg, ls[j], t as nat, x) <= bytes_from(h, cfg, ls[j], n as nat, x)
            && bytes_from(h, cfg, ls[j], n as nat, x) <= u64::MAX / 4,
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t as nat, x),
{
    lemma_unfit_read(h, cfg, run, units, ts, ls, q, i, c, j, x, n);
}

/// ... at the read `h[..n]` itself.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, q: int, i: int, c: ConnId,
    j: int, x: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= q < units.len(),
        0 <= i <= units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= n <= run[q].hist.len(),
        bytes_from(h, cfg, ls[j], n as nat, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), n as nat, x),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    let (z, a) = (ls[j], ls[j].acts.drop_last());
    assert(j < led_of(run, units, q).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, q);
        reveal(world_ok);
    }
    lemma_one_path(h, cfg, run, units, ls, q, c, j, x);
    lemma_apart(h, cfg, run, units, q, c);
    lemma_born_at(h, cfg, run, units, ts, j);
    let tr0 = tr(run[q].slots[c].q.h3s.conn.paths.paths, 0);
    assert(born(ts[j]) == born(z)) by {
        lemma_same_born(ts[j], z);
    }
    assert(born(ts[j]) < run[q].hist.len()) by {
        lemma_born_before(h, cfg, run, units, ts, q, i, c, j);
    }
    lemma_view_recv(h, cfg, run, units, ts, q, c, j, x, n);
    lemma_bytes_blind(h, cfg, ts[j], z, n as nat, x);
    lemma_sent_upto(h, cfg, run, units, q, j, z, x);
    lemma_no_room(tr0, bytes_to(h, a, x), bytes_from(h, cfg, z, n as nat, x));
}

// =====================================================================================================================
// The read that ended the wait
// =====================================================================================================================

/// The log's numbers used up, seen in the acts.
#[verifier::spinoff_prover]
proof fn lemma_numbers_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c),
        quic::api_spec::numbered::spent_all(run[p].slots[c].q.h3s.conn.out_log),
    ensures
        numbers_out(h, led_of(run, units, p).0.ls[led_of(run, units, p).0.who[c]].acts),
{
    crate::client_reset::lemma_view_told(h, cfg, run, units, p, c);
    let (l, q) = (led_of(run, units, p).0.ls[led_of(run, units, p).0.who[c]], run[p].slots[c].q);
    lemma_logs_as(h, run[p], l, q);
    lemma_spent_numbers(h, l.acts, q.h3s.conn);
}

proof fn lemma_spent_numbers(h: Seq<Ev>, a: Seq<Act>, c: quic::api_spec::conn_view::SpecConn)
    requires
        logs_as(h, a, c),
        quic::api_spec::numbered::spent_all(c.out_log),
    ensures
        numbers_out(h, a),
{
    reveal(logs_as);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    lemma_spent_acts(h, a, c.out_log);
}

/// The connection `q` of a clock read, neither open nor Closed: it was held back, or it had an end that its acts show.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_shut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= p < units.len(),
        units[p] matches Unit::Observe { e } && e is Clock,
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed),
    ensures
        ({
            let (a, at) = (led_of(run, units, p).0.ls[j].acts, run[p].hist.len() as int);
            holds_back(run[p], units[p], c) || closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some
                || run[p].slots[c].q.h3s.conn.v_phase_spec() is Draining && !peer_end(run[p].slots[c].q.h3s.conn) || numbers_out(h, a)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[p], led_of(run, units, p).0);
    let (a, q) = (w.ls[j].acts, s.slots[c].q);
    let at = s.hist.len() as int;
    assert(unit_ok(s, units[p], run[p + 1]) && run_ok(h, cfg, run, units) && server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_over(h, cfg, run, units, p, c);
    assert(quictls::shut::close_logged(q.h3s.conn) && (q.h3s.conn.v_phase_spec() is Draining ==> peer_end(q.h3s.conn) || token_end(s.hist, q.h3s.conn))) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, p);
    if q.h3s.conn.v_phase_spec() is Closing && q.h3s.conn.v_closes() == 0 {
        crate::gone::lemma_clock_holds(s, units[p], run[p + 1], c);
        if !holds_back(s, units[p], c) {
            lemma_numbers_at(h, cfg, run, units, p, c);
        }
    } else {
        crate::client_reset::lemma_view_told(h, cfg, run, units, p, c);
        lemma_logs_as(h, s, w.ls[j], q);
        let x = q.h3s.conn;
        if peer_end(x) {
            lemma_peer_told(h, a, x);
        } else if !(x.v_phase_spec() is Draining) {
            assert(closed_sent(x)) by {
                reveal(quictls::shut::close_logged);
            }
            lemma_closed_told(h, a, x);
        }
    }
}

/// A close of ours, the client's, or its reset, in the first acts of a life is in all of them.
proof fn lemma_us_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        closed_by_us(h, a) is Some,
    ensures
        closed_by_us(h, b) is Some,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_us_on(h, a, b.drop_last());
    }
}

proof fn lemma_frames_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        frames_in(h, a).is_prefix_of(frames_in(h, b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_frames_on(h, a, b.drop_last());
    }
}

proof fn lemma_close_on(f: Seq<Fr>, g: Seq<Fr>)
    requires
        f.is_prefix_of(g),
        last_close(f) is Some,
    ensures
        last_close(g) is Some,
    decreases g.len(),
{
    if f.len() == g.len() {
        assert(f =~= g);
    } else {
        assert(f.is_prefix_of(g.drop_last()));
        lemma_close_on(f, g.drop_last());
    }
}

/// An end, or numbers used up, that the logs of a view's connection showed, the whole acts show: the view's are the first of them.
#[verifier::spinoff_prover]
proof fn lemma_end_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at2: int)
    requires
        a.is_prefix_of(b),
        b.len() > 0 && b.last() is Gone,
        closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || numbers_out(h, a),
    ensures
        end_told_late(h, b.drop_last(), at2),
{
    let g = b.drop_last();
    assert(closed_by_us(h, b) == closed_by_us(h, g));
    assert(frames_in(h, b) =~= frames_in(h, g));
    lemma_frames_on(h, a, b);
    if closed_by_us(h, a) is Some {
        lemma_us_on(h, a, b);
    } else if last_close(frames_in(h, a)) is Some {
        lemma_close_on(frames_in(h, a), frames_in(h, b));
    } else {
        let k = choose|k: quic::payload::PacketKind| #[trigger] count_of(pkts(h, a), k) >= quic::api_spec::numbered::spent_count(k);
        assert(b.take(a.len() as int) =~= a);
        crate::early_facts::lemma_count_upto(h, b, a.len() as int, k);
        assert(pkts(h, b) =~= pkts(h, g));
        assert(count_of(pkts(h, g), k) >= quic::api_spec::numbered::spent_count(k));
    }
    reveal(end_told_late);
}

/// The same of the acts of view `p`, which the whole life's begin with but for loss recovery's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, j: int, z: Seq<Act>, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= units.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
        z == whole_of(run, units, units.len() as int)[j],
        z.len() > 0 && z.last() is Gone,
        run[p].hist.len() <= at,
        starts(led_of(run, units, p).0.ls[j].acts),
        ({
            let a = led_of(run, units, p).0.ls[j].acts;
            closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || numbers_out(h, a)
        }),
    ensures
        end_told_late(h, z.drop_last(), at),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let fs = whole_of(run, units, p);
    let a = led_of(run, units, p).0.ls[j].acts;
    lemma_wholes_upto(h, cfg, run, units, p, p);
    assert(0 <= j < fs.len() && strip(fs[j]) == strip(a) && starts(fs[j])) by {
        reveal(wholes);
    }
    lemma_wholes_upto(h, cfg, run, units, p, n);
    assert(fs[j].is_prefix_of(z));
    lemma_blind(h, fs[j]);
    lemma_blind(h, a);
    lemma_blind_closed(h, fs[j]);
    lemma_blind_closed(h, a);
    assert(frames_in(h, fs[j]) == frames_in(h, a) && pkts(h, fs[j]) == pkts(h, a));
    assert(closed_by_us(h, fs[j]) == closed_by_us(h, a));
    lemma_end_on(h, fs[j], z, at);
}

/// A view `p` that had the connection shut, not Closed and not held back: the acts of its life up to the drop at view `i` say why.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_shut_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, i: int, c: ConnId, j: int,
    z: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= p < i < units.len(),
        units[p] matches Unit::Observe { e } && e is Clock,
        stays(run, c, p, i),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed),
        z == whole_of(run, units, units.len() as int)[j],
        z.len() > 0 && z.last() is Gone,
        starts(z.drop_last()),
        starts(led_of(run, units, p).0.ls[j].acts),
        starts(led_of(run, units, i).0.ls[j].acts),
        strip(z.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
    ensures
        holds_back(run[p], units[p], c) || end_told_late(h, z.drop_last(), run[i].hist.len() as int),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units) && server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    assert(run[p].slots.contains_key(c)) by {
        assert(stays(run, c, p, i));
    }
    lemma_shut_at(h, cfg, run, units, ts, p, c, j);
    if !holds_back(run[p], units[p], c) {
        let q = run[p].slots[c].q.h3s.conn;
        if q.v_phase_spec() is Draining && !peer_end(q) {
            crate::gone_held::lemma_hist(h, cfg, run, units, i);
            crate::token_drain::lemma_drained_on(h, cfg, run, units, p, i, c, z.drop_last());
        } else {
            crate::named::lemma_later(h, cfg, run, units, p, i);
            reveal(crate::named::later);
            lemma_view_on(h, cfg, run, units, p, j, z, run[i].hist.len() as int);
        }
    }
}

/// `lemma_shut_seen` of a life as the drop has it: a view with the connection not held back is no such one where the acts say nothing.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_shut_lifted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, p: int)
    requires
        crate::gone_lift::lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= p < i,
        stays(run, c, p, i),
        units[p] matches Unit::Observe { e } && e is Clock,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed),
        !holds_back(run[p], units[p], c),
        !end_told_late(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
    ensures
        false,
{
    hide(server_ok_run);
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(j < led_of(run, units, i).0.ls.len()) by {
        crate::waited_lives::lemma_life_kept(h, cfg, run, units, p, i, j);
        crate::named::lemma_later(h, cfg, run, units, p, i);
        reveal(crate::named::later);
    }
    let (a, e) = (led_of(run, units, p).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    assert(e == ts[j].acts.drop_last());
    assert(starts(e) && starts(ls[j].acts.drop_last()));
    assert(strip(ls[j].acts.drop_last()) == strip(e));
    assert(starts(a)) by {
        crate::waited_lives::lemma_life_kept(h, cfg, run, units, p, i, j);
        reveal(crate::named::later);
        if a.len() > 0 {
            assert(a[0] == e[0]);
        }
    }
    let z = ls[j].acts;
    assert(z == whole_of(run, units, units.len() as int)[j]);
    assert(run_told(h, cfg, run, units, ts));
    assert(z.len() > 0 && z.last() is Gone);
    assert(0 <= p < i < units.len());
    assert(stays(run, c, p, i));
    assert(led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j);
    lemma_shut_seen(h, cfg, run, units, ts, p, i, c, j, ls[j].acts);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// A view that found slot `c` held back, and had seen the history up to the read `h[k]` that ended a wait: the wait's own view, where the
/// close was found held back before it, or else the earlier one `p0`.
#[verifier::spinoff_prover]
proof fn lemma_woken_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p0: int, p: int, i: int,
    c: ConnId, j: int, k: int, z: Seq<Act>) -> (q: int)
    requires
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= p0 < i < units.len(),
        0 <= p < units.len(),
        stays(run, c, p0, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        holds_back(run[p0], units[p0], c),
        units[p] == (Unit::Observe { e: h[k] }),
        h[k] matches Ev::Clock { slept: Some(_), .. },
        run[p].hist.len() == k < run[i].hist.len(),
        j < led_of(run, units, p).0.ls.len(),
        0 <= j < ts.len(),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        starts(ts[j].acts.drop_last()),
        z == whole_of(run, units, units.len() as int)[j],
        z.len() > 0 && z.last() is Gone,
        starts(z.drop_last()),
        strip(z.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        !end_told_late(h, z.drop_last(), run[i].hist.len() as int),
    ensures
        0 <= q < units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        k <= run[q].hist.len(),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    if p <= p0 {
        assert(run[p].hist.len() <= run[p0].hist.len()) by {
            crate::named::lemma_later(h, cfg, run, units, p, p0);
            reveal(crate::named::later);
        }
        assert(stays(run, c, p0, i));
        lemma_who_back(h, cfg, run, units, p0, i, c);
        assert(run[p0].slots.contains_key(c));
        p0
    } else {
        assert(p < i) by {
            if p >= i {
                crate::named::lemma_later(h, cfg, run, units, i, p);
                reveal(crate::named::later);
            }
        }
        lemma_slot_before(h, cfg, run, units, p, i, c, j);
        assert(stays(run, c, p0, p)) by {
            assert forall|m: int| p0 <= m <= p implies (#[trigger] run[m]).slots.contains_key(c) by {
                assert(stays(run, c, p0, i));
            }
        }
        assert(!(run[p0].slots[c].q.h3s.conn.v_phase_spec() is Open));
        crate::gone_tls::lemma_shut_log(h, cfg, run, units, p0, p, c);
        // a server that waits has no Closed connection
        assert(!(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed)) by {
            assert(run[p].slots.contains_key(c)) by {
                assert(stays(run, c, p, i));
            }
            assert(unit_ok(run[p], units[p], run[p + 1])) by {
                reveal(run_told);
            }
            assert(crate::requests::at_rest(run[p]));
            assert(!crate::units::work_due(run[p].slots[c].q));
            reveal(crate::units::work_due);
        }
        let e = led_of(run, units, p).0.ls[j].acts;
        assert(starts(e) && starts(led_of(run, units, i).0.ls[j].acts)) by {
            crate::waited_lives::lemma_life_kept(h, cfg, run, units, p, i, j);
            reveal(crate::named::later);
            if e.len() > 0 {
                assert(e[0] == ts[j].acts.drop_last()[0]);
            }
        }
        assert(stays(run, c, p, i));
        lemma_shut_seen(h, cfg, run, units, ts, p, i, c, j, z);
        assert(run[p].slots.contains_key(c)) by {
            assert(stays(run, c, p, i));
        }
        p
    }
}

/// The unit of the clock read `k` that a life `z`, the `j`th whole, has before its drop.
#[verifier::spinoff_prover]
proof fn lemma_woken_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, j: int, k: int) -> (p: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        z.acts == whole_of(run, units, units.len() as int)[j],
        z.acts.len() > 0,
        z.acts.drop_last().contains(Act::Tick { at: k }),
    ensures
        0 <= p < units.len(),
        run[p].hist.len() == k,
        units[p] == (Unit::Observe { e: h[k] }),
        j < led_of(run, units, p).0.ls.len(),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    let a = z.acts.drop_last();
    let v = choose|v: int| 0 <= v < a.len() && a[v] == (Act::Tick { at: k });
    assert(z.acts[v] == (Act::Tick { at: k }));
    crate::slept::lemma_read_unit(h, cfg, run, units, units.len() as int, j, v, k)
}

/// The close did not fit: of the slot `c` that was dropped at view `i`, held back at view `p0`, and of the read `h[k]` that ended a wait.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_woken_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, p0: int, i: int,
    c: ConnId, j: int, x: Addr, k: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= p0 < i < units.len(),
        stays(run, c, p0, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        holds_back(run[p0], units[p0], c),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        starts(ts[j].acts.drop_last()),
        starts(ls[j].acts.drop_last()),
        strip(ls[j].acts.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        !end_told_late(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !validated(h, ls[j].acts.drop_last(), x),
        slept_since(h, cfg, ls[j], ls[j].acts.drop_last(), k, x),
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t as nat, x),
{
    hide(server_ok_run);
    let (z, a) = (ls[j], ls[j].acts.drop_last());
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let p = lemma_woken_read(h, cfg, run, units, z, j, k);
    lemma_read_before(h, cfg, run, units, ts, i, j, a, k);
    let q = lemma_woken_view(h, cfg, run, units, ts, p0, p, i, c, j, k, z.acts);
    lemma_unfit_at(h, cfg, run, units, ts, ls, q, i, c, j, x, k);
}

/// The clock read `h[k]` that the acts of view `i` hold was before that view.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_read_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, j: int, a: Seq<Act>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        ts == led_of(run, units, units.len() as int).0.ls,
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        a.contains(Act::Tick { at: k }),
    ensures
        0 <= k < run[i].hist.len(),
{
    hide(server_ok_run);
    let f = led_of(run, units, i).0.ls[j].acts;
    let s = choose|v: int| 0 <= v < a.len() && a[v] == (Act::Tick { at: k });
    lemma_led_heard(h, cfg, run, units, i);
    crate::recs::lemma_owned_in(run[i], led_of(run, units, i).0, j);
    let v = lemma_place(f, a, s);
    assert(blank(f[v]) == blank(a[s]));
    assert(f[v] == (Act::Tick { at: k }));
    reveal(crate::recs::acts_in);
}

/// What `closed_woken` says of the one address of a life.
proof fn lemma_woken_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, x: Addr) -> (r: (int, int))
    requires
        closed_woken(h, cfg, l, a, at),
        one_address(h, l, x),
        crate::gone_first::took_whole(h, cfg, l),
        l.acts.len() > 0 && l.acts.last() is Gone && a == l.acts.drop_last(),
    ensures
        woken_close_at(h, cfg, l, a, at, r.0),
        crate::gone_first::took_far(h, a, r.0) && !end_told_late(h, a, at) && !asked_ever(h, a) && time_of(h, a) < u64::MAX,
        !validated(h, a, x),
        slept_since(h, cfg, l, a, r.1, x),
{
    let s = choose|s: int| #[trigger] woken_close_at(h, cfg, l, a, at, s);
    let k = choose|k: int| #[trigger] slept_since(h, cfg, l, a, k, x);
    (s, k)
}

/// Of the whole life of a connection to `x` whose close was held back, the server having waited after the client's last datagram: `ts` are
/// the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_woken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_woken(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let (s, k) = lemma_woken_facts(h, cfg, l, a, at, x);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    reveal(crate::gone_lift::lift_from);
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(at == run[i].hist.len() as int);
    assert(strip(a) == strip(a0) && starts(a) && starts(a0));
    assert(j < led_of(run, units, i).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
    lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
    if held_since(run, units, i, c) {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        lemma_woken_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, k);
        crate::gone_closed::lemma_before(h, l, x);
        assert(current_path(h, cfg, l, a) == x) by {
            crate::home::lemma_home_path(h, cfg, l, a, x);
        }
        crate::gone_closed::lemma_home_stays(h, cfg, l, a, s + 1, x);
        lemma_held_ok(h, cfg, l, s);
    } else {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    }
}

} // verus!
