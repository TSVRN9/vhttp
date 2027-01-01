//! A close that the amplification limit holds back is not owed: at a clock read, a closing connection with no close sent has less than
//! `CLOSE_DATAGRAM_MAX` of budget on its path (`gone::holds_back`), the path counts as sent what the acts sent (`amps`) and as received no less
//! than what the statement counts (`amps_named`), so no datagram of 1200 bytes may go there (`master::may_answer`). Of a client that stayed at
//! one address. A closing connection with no close sent took no Handshake packet, be it the one that closed it (`quic` would have the path
//! validated, `held::lemma_held_back`), and a client that stayed answers no challenge: so it has not validated its address.
#![allow(unused_imports)]
use tls::flight::Level;
use quic::datagram::SpecOutDatagram;
use quic::api_spec::held::{handshake_closed, handshake_sent, has_close, hs_logged};
use crate::shut_owes::closed_in;
use crate::outs::{sent_log, sents};
use vstd::prelude::*;

use crate::exact::{led_of, lives_are};
use crate::gone_held::*;
use crate::outs::lives_told;
use crate::turn_lives::{clock_next, leads, ticks_all};
use crate::gone_told::{lemma_addrs_upto, lemma_who_back};
use crate::heard_step::*;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::gone::answered_by;
use crate::master::*;
use crate::moves::*;
use crate::moves::lemma_run_len;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::soon::{lemma_clock_unit, lemma_view_at};
use crate::still::{all_within, lemma_folds_then, within};
use crate::strip::*;
use crate::theorem::*;
use crate::client_reset::{lemma_view_told, life_like};
use crate::heard::told_by;
use crate::wake::timer_of;
use crate::woven::*;
use crate::wrote::*;
use quic::amp::{lacks_room, recv_sum, sent_sum};
use quic::api_spec::path_heard::tr;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::conn::CLOSE_DATAGRAM_MAX;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::{got_is, got_pkts, was_got};
use quictls::api_spec::qs_gone::hs_got;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_tls::{answers, ran_ok, tls_fold};
use tls::flight::SpecTlsEvent;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

/// `q` took a Handshake packet, be it the one that closed it.
pub open spec fn hs_taken(q: SpecQuicServer) -> bool {
    exists|j: int| 0 <= j < q.h3s.conn.rx_log.len() && (#[trigger] q.h3s.conn.rx_log[j]).p.kind is Handshake
}

/// The connection of `q` closes, has sent no close and can number one (row close-dry-held: one that cannot is left in the premise), and by the acts until the clock read `h[n]` its client stayed at one address. (The
/// bytes condition is of a connection with no Handshake packet, where the client has not validated its address: no more than 2^64 bytes go to
/// such an address, and `quic`'s limit holds there all the same. One that took a Handshake packet is not met at a clock read at all.)
pub open spec fn close_held(q: SpecQuicServer, h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& q.h3s.conn.v_phase_spec() is Closing && q.h3s.conn.v_closes() == 0 && !q.h3s.conn.v_pn_dry()
    &&& until_tick(l, n) matches Some(a) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x) && (hs_taken(q) || bytes_to(h.take(n), a, x)
        + CLOSE_DATAGRAM_MAX <= u64::MAX)
}

/// What is among the frames was counted.
proof fn lemma_counted(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        times_in(fs, fs[i].f) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_counted(fs.drop_last(), i);
    }
}

/// Nothing forgot the path: the acts since it was last forgotten are all of them.
proof fn lemma_not_dropped(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Dropped),
    ensures
        since_drop(h, a, to) == a,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[a.len() - 1] == a.last());
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !(#[trigger] a.drop_last()[i] is Dropped) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_not_dropped(h, a.drop_last(), to);
        assert(a.drop_last().push(a.last()) =~= a);
    }
}

/// A packet that the log has as taken is among those taken.
proof fn lemma_got_among(log: Seq<TlsCall>, i: int)
    requires
        0 <= i < log.len(),
        log[i] is Got,
    ensures
        exists|m: int| 0 <= m < got_pkts(log).len() && #[trigger] got_pkts(log)[m] == log[i]->Got_p,
    decreases log.len(),
{
    let t = got_pkts(log);
    if i == log.len() - 1 {
        assert(t[t.len() - 1] == log[i]->Got_p);
    } else {
        assert(log.drop_last()[i] == log[i]);
        lemma_got_among(log.drop_last(), i);
        let m = choose|m: int| 0 <= m < got_pkts(log.drop_last()).len() && #[trigger] got_pkts(log.drop_last())[m] == log[i]->Got_p;
        assert(t[m] == log[i]->Got_p);
    }
}

/// The client that stayed has proved no address, where its connection took no Handshake packet: no act opened one, and it answered no
/// challenge.
#[verifier::spinoff_prover]
proof fn lemma_unproved(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, q: SpecQuicServer, z: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        told_by(h, chains, l, q.log),
        pkts_told(q),
        strip(a) == strip(l.acts),
        stayed_till(h, z, a, n, x),
        !hs_taken(q),
    ensures
        !validated(h.take(n), a, x),
{
    assert forall|e: int| 0 <= e < a.len() implies !((#[trigger] a[e]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
        if a[e] matches Act::Opened { p, .. } && p.kind is Handshake {
            lemma_hs_in(h, chains, l, q, a);
        }
    }
    lemma_unanswered(h.take(n), h, z, a, n, x);
}

/// An act that opened a Handshake packet is of one the connection took.
#[verifier::spinoff_prover]
proof fn lemma_hs_in(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, q: SpecQuicServer, a: Seq<Act>)
    requires
        told_by(h, chains, l, q.log),
        pkts_told(q),
        strip(a) == strip(l.acts),
        exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
    ensures
        hs_taken(q),
{
    crate::home_tally::lemma_hs_told(h, chains, l, q.log, a);
    let pn = choose|pn: u64| #[trigger] was_got(q.log, PacketKind::Handshake, pn);
    assert(exists|m: int| 0 <= m < q.log.len() && got_is(#[trigger] q.log[m], PacketKind::Handshake, pn)) by {
        reveal(was_got);
    }
    let m = choose|m: int| 0 <= m < q.log.len() && got_is(#[trigger] q.log[m], PacketKind::Handshake, pn);
    lemma_got_among(q.log, m);
    let t = choose|t: int| 0 <= t < got_pkts(q.log).len() && #[trigger] got_pkts(q.log)[t] == q.log[m]->Got_p;
    assert(rx_pkts(q.h3s.conn) == got_pkts(q.log)) by {
        reveal(pkts_told);
    }
    assert(rx_pkts(q.h3s.conn)[t] == q.h3s.conn.rx_log[t].p);
    assert(q.h3s.conn.rx_log[t].p.kind is Handshake);
}

/// A client that stayed answered no challenge.
#[verifier::spinoff_prover]
proof fn lemma_unanswered(g: Seq<Ev>, h: Seq<Ev>, z: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        stayed_till(h, z, a, n, x),
    ensures
        !answered_in(g, since_drop(g, a, x), x, false),
{
    assert forall|e: int| 0 <= e < a.len() implies !(#[trigger] a[e] is Dropped) by {}
    lemma_not_dropped(g, a, x);
    reveal(answered_in);
    if answered_in(g, a, x, false) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(
            g,
            a.take(i),
            x,
            d,
            false,
        );
        let b = a.take(i + 1);
        crate::uses_rest::lemma_no_response(g, h, z, a, b, n, x, d);
        assert(b.drop_last() =~= a.take(i) && b.last() == a[i]);
        let p = a[i]->Opened_p;
        let m = choose|m: int| 0 <= m < p.frames.len() && p.frames[m] == SpecFrame::PathResponse(d);
        let at = a[i]->Opened_at;
        let more = frs(p.kind, p.pn, time_of(g, a.take(i)), ev_peer(g[at]), p.frames);
        assert(more[m].f == p.frames[m]);
        let before = frames_in(g, a.take(i));
        assert(frames_in(g, b) =~= before + frs(p.kind, p.pn, time_of(g, b), ev_peer(g[at]), p.frames));
        assert(frames_in(g, b)[before.len() + m].f == SpecFrame::PathResponse(d));
        lemma_counted(frames_in(g, b), before.len() + m);
    }
}

/// The run's side of it, at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_view_unproved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, z: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        strip(a) == strip(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
        stayed_till(h, z, a, n, x),
        !hs_taken(run[i].slots[c].q),
    ensures
        !validated(h.take(n), a, x),
{
    hide(server_ok_run);
    hide(run_ok);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    lemma_view_told(h, cfg, run, units, i, c);
    assert(told_by(h, s.cfg.chains, l, q.log) && pkts_told(q)) by {
        reveal(life_like);
    }
    lemma_unproved(h, s.cfg.chains, l, q, z, a, n, x);
}

/// Every act of a life of the run is of an event of `h`.
#[verifier::spinoff_prover]
proof fn lemma_lives_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        all_within(ls[j].acts, h.len() as int),
        ls[j].acts.len() > 0 && (ls[j].acts[0] is Opened || ls[j].acts[0] is Refused),
{
    hide(server_ok_run);
    let k = units.len() as int;
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(w.ls == ls) by {
        reveal(lives_are);
    }
    let l = w.ls[j];
    let a = l.acts;
    lemma_led_heard(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert(life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    reveal(crate::came::all_came);
    assert(ticks_ok(s.hist, l) && owns(s.hist, w.owner, l, j));
    assert(crate::came::came(s.hist, s.cfg, l, a.take(0), a[0]));
    assert forall|i: int| 0 <= i < a.len() implies within(#[trigger] a[i], h.len() as int) by {
        assert(crate::came::came(s.hist, s.cfg, l, a.take(i), a[i]));
        match a[i] {
            Act::Opened { at, .. } | Act::Refused { at, .. } | Act::Reset { at } | Act::Sent { at, .. } => {
                assert(takes(a[i], at));
            },
            _ => {},
        }
    }
}

/// The acts of `l` that the history `g` until the clock read `h[n]` says anything of are its acts until then.
proof fn lemma_prefix_within(h: Seq<Ev>, l: Life, n: int, t: int)
    requires
        life_timed(h, l),
        t < n,
        until_tick(l, n) matches Some(a) && all_within(a, n),
        until_tick(l, t) is Some,
    ensures
        all_within(until_tick(l, t)->0, n),
{
    let ia = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: n });
    let ib = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(ib < ia) by {
        if ia < ib {
            assert(l.acts[ia] == (Act::Tick { at: n }) && l.acts[ib] == (Act::Tick { at: t }));
        }
    }
    let (a, b) = (l.acts.take(ia), l.acts.take(ib));
    assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], n) by {
        assert(b[i] == a[i]);
    }
}

/// Those done before `h[at]` are of events before it.
proof fn lemma_before_within(h: Seq<Ev>, l: Life, at: int, n: int)
    requires
        all_within(l.acts, h.len() as int),
        0 <= at < n,
    ensures
        all_within(acts_before(l, at), n),
{
    let f = |x: Act| before(x, at);
    let b = acts_before(l, at);
    assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], n) by {
        l.acts.lemma_filter_pred(f, i);
        l.acts.lemma_filter_contains_rev(f, b[i]);
        assert(b.contains(b[i]));
        let k = choose|k: int| 0 <= k < l.acts.len() && l.acts[k] == b[i];
        assert(within(l.acts[k], h.len() as int));
    }
}

/// An ID that names the connection by the history until the clock read names it by the whole one.
proof fn lemma_names_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, at: int, c: Seq<u8>)
    requires
        0 <= at < n <= h.len(),
        life_timed(h, l),
        all_within(l.acts, h.len() as int),
        until_tick(l, n) matches Some(a) && all_within(a, n),
        names(h.take(n), cfg, l, at, c),
    ensures
        names(h, cfg, l, at, c),
{
    let g = h.take(n);
    assert(h.take(g.len() as int) == g);
    crate::master_proof::lemma_tick_prefix(g, h, at);
    let t = tick_of(g, at);
    crate::amps_named::lemma_tick_le(g, at);
    if until_tick(l, t) is Some {
        let b = until_tick(l, t)->0;
        lemma_prefix_within(h, l, n, t);
        lemma_folds_then(h, g, cfg, l, b);
    } else if t < born(l) < at {
        let b = acts_before(l, at);
        lemma_before_within(h, l, at, n);
        lemma_folds_then(h, g, cfg, l, b);
    }
}

/// So what the statement counts by that history is no more than by the whole one.
pub(crate) proof fn lemma_bytes_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, k: int, x: Addr)
    requires
        0 <= k <= n <= h.len(),
        life_timed(h, l),
        all_within(l.acts, h.len() as int),
        until_tick(l, n) matches Some(a) && all_within(a, n),
    ensures
        bytes_from(h.take(n), cfg, l, k as nat, x) <= bytes_from(h, cfg, l, k as nat, x),
    decreases k,
{
    if k > 0 {
        let g = h.take(n);
        lemma_bytes_then(h, cfg, l, n, k - 1, x);
        assert(g[k - 1] == h[k - 1]);
        if g[k - 1] is Recv && k - 1 != born(l) {
            if dcid_of(ev_data(g[k - 1])) is Some && names(g, cfg, l, k - 1, dcid_of(ev_data(g[k - 1]))->0) {
                lemma_names_then(h, cfg, l, n, k - 1, dcid_of(ev_data(g[k - 1]))->0);
            }
        }
    }
}

/// What was sent, by that history as by the whole one.
pub(crate) proof fn lemma_to_then(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= h.len(),
        all_within(a, n),
    ensures
        bytes_to(h.take(n), a, x) == bytes_to(h, a, x),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], n) by {
            assert(b[i] == a[i]);
        }
        lemma_to_then(h, b, n, x);
        assert(within(a[a.len() - 1], n));
        if let Act::Sent { at, .. } = a.last() {
            assert(h.take(n)[at] == h[at]);
        }
    }
}

/// The run's side of it: what the path of the view counted.
pub(crate) proof fn lemma_view_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i).0, j, x),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i].slots[c].q.h3s.conn.v_closes() == 0,
        !run[i].slots[c].q.h3s.conn.v_pn_dry() || crate::gone::holds_back(run[i], units[i], c),
    ensures
        ({
            let t = tr(run[i].slots[c].q.h3s.conn.paths.paths, 0);
            &&& lacks_room(t, CLOSE_DATAGRAM_MAX as nat)
            &&& sent_sum(t) == bytes_to(h, led_of(run, units, i).0.ls[j].acts, x)
            &&& run[i].slots[c].addrs.contains_key(0) && run[i].slots[c].addrs[0] == x
        }),
        !hs_taken(run[i].slots[c].q),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let v = s.slots[c].q.h3s.conn;
    assert(unit_ok(s, units[i], run[i + 1]));
    crate::gone::lemma_clock_holds(s, units[i], run[i + 1], c);
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
        reveal(crate::dropped::slot_sound);
    }
    lemma_apart(h, cfg, run, units, i, c);
    let m = s.slots[c].addrs;
    lemma_slots_on_paths(h, cfg, run, units, i);
    assert(slot_on_paths(s.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_addrs_upto(h, cfg, run, units, i);
    lemma_all_at(h, s, w, c, j, x);
    lemma_only_path(v, m, x);
    quic::api_spec::conn_paths::lemma_conn_paths(v);
    assert forall|p: quic::datagram::PathId, q: quic::datagram::PathId| #[trigger] v.paths.paths.has(p) && #[trigger] v.paths.paths.has(q) implies p == q by {
        assert(m.contains_key(p) && m.contains_key(q));
    }
    assert(!hs_taken(s.slots[c].q)) by {
        assert forall|k: int| 0 <= k < v.rx_log.len() implies !((#[trigger] v.rx_log[k]).p.kind is Handshake) by {
            quic::api_spec::held::lemma_held_back(v, k);
        }
    }
}

/// The room is short by the statement's count too.
proof fn lemma_short(t: Seq<quic::amp::AmpEv>, to: nat, from: nat)
    requires
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t) == to,
        from <= recv_sum(t),
        to + CLOSE_DATAGRAM_MAX <= u64::MAX,
    ensures
        !(to + MIN_INITIAL_DATAGRAM <= 3 * from),
{
}

/// The acts until the clock read are of events before it, as are those of the life until any earlier one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, c: ConnId, z: Life, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::strip::same_life(ls[j], z),
        0 <= j < ls.len(),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
    ensures
        all_within(z.acts, h.len() as int),
        all_within(a, run[i].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_lives_within(h, cfg, run, units, ls, j);
    assert(all_within(z.acts, h.len() as int)) by {
        reveal(crate::strip::same_life);
        crate::shut_silent::lemma_within_alike(ls[j].acts, z.acts, h.len() as int);
    }
    crate::shut_silent::lemma_acts_in(h, cfg, run, units, i, c);
    crate::shut_silent::lemma_within_alike(led_of(run, units, i).0.ls[j].acts, a, run[i].hist.len() as int);
}

/// The life was born by the view, and its clock reads are reads.
#[verifier::spinoff_prover]
proof fn lemma_view_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ls.len(),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        born(ls[j]) < run[i].hist.len(),
        ticks_ok(h, ls[j]),
        ls[j].acts.len() > 0,
{
    hide(server_ok_run);
    hide(run_ok);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    crate::moves::lemma_run_len(h, cfg, run, units);
    lemma_born_at(h, cfg, run, units, ls, j);
    lemma_born_before(h, cfg, run, units, ls, i, i, c, j);
    assert(ticks_ok(h, ls[j])) by {
        reveal(ticks_all);
    }
}

/// At the view, the path counts as received no less than what the statement counts for the run's life by the whole history.
#[verifier::spinoff_prover]
proof fn lemma_view_came(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ls.len(),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i].slots[c].addrs.contains_key(0) && run[i].slots[c].addrs[0] == x,
    ensures
        bytes_from(h, cfg, ls[j], run[i].hist.len(), x) <= recv_sum(tr(run[i].slots[c].q.h3s.conn.paths.paths, 0)),
{
    hide(server_ok_run);
    lemma_view_born(h, cfg, run, units, ls, i, j, c);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    lemma_view_recv(h, cfg, run, units, ls, i, c, j, x, run[i].hist.len() as int);
}

/// And the same for the life with loss recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_came_blind(h: Seq<Ev>, cfg: SpecConfig, t: Life, z: Life, n: nat, x: Addr)
    requires
        crate::strip::same_life(t, z),
        life_timed(h, t),
        life_timed(h, z),
    ensures
        bytes_from(h, cfg, z, n, x) <= bytes_from(h, cfg, t, n, x),
{
    lemma_same_born(t, z);
    lemma_bytes_blind(h, cfg, t, z, n, x);
}

/// The server is where its client stayed.
pub(crate) proof fn lemma_at_home(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= h.len(),
        stayed_till(h, z, a, n, x),
        all_within(a, n),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
    ensures
        current_path(h.take(n), cfg, z, a) == x,
{
    let g = h.take(n);
    assert(crate::home::homebody(g, a, x)) by {
        reveal(crate::home::homebody);
        assert forall|q: int| 0 <= q < a.len() implies crate::home::home_act(g, #[trigger] a[q], x) by {
            assert(within(a[q], n));
        }
    }
    crate::home::lemma_home_path(g, cfg, z, a, x);
}

/// No datagram of 1200 bytes may go where the path counted `t`.
proof fn lemma_cannot(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, x: Addr, t: Seq<quic::amp::AmpEv>)
    requires
        current_path(g, cfg, z, a) == x,
        !validated(g, a, x),
        bytes_to(g, a, x) + CLOSE_DATAGRAM_MAX <= u64::MAX,
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t) == bytes_to(g, a, x),
        bytes_from(g, cfg, z, g.len(), x) <= recv_sum(t),
    ensures
        !may_answer(g, cfg, z, a),
{
    lemma_short(t, bytes_to(g, a, x), bytes_from(g, cfg, z, g.len(), x));
}

/// The first act until a clock read is the life's first, the datagram that began it.
#[verifier::spinoff_prover]
proof fn lemma_first_act(h: Seq<Ev>, t: Life, z: Life, n: int)
    requires
        crate::strip::same_life(t, z),
        t.acts.len() > 0 && (t.acts[0] is Opened || t.acts[0] is Refused),
        until_tick(z, n) is Some,
    ensures
        until_tick(z, n)->0.len() > 0,
        until_tick(z, n)->0[0] is Opened || until_tick(z, n)->0[0] is Refused,
{
    reveal(crate::strip::same_life);
    lemma_strip_first(t.acts);
    lemma_strip_first(z.acts);
    let q = choose|q: int| 0 <= q < z.acts.len() && z.acts[q] == (Act::Tick { at: n });
    assert(q > 0);
}

#[verifier::spinoff_prover]
proof fn lemma_view_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, z: Life, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        crate::strip::same_life(ls[j], z),
        until_tick(z, n) is Some,
    ensures
        until_tick(z, n)->0.len() > 0,
        until_tick(z, n)->0[0] is Opened || until_tick(z, n)->0[0] is Refused,
{
    hide(server_ok_run);
    lemma_lives_within(h, cfg, run, units, ls, j);
    lemma_first_act(h, ls[j], z, n);
}

/// What `told_ok` gives of the run and of life `j`.
#[verifier::spinoff_prover]
proof fn lemma_held_told_of(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        0 <= j < ms.len(),
    ensures
        over_all(t.r, h),
        woven_at_ok(t),
        server_ok_run(h, cfg, t.run, t.units),
        lives_are(t.run, t.units, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        life_timed(h, ms[j]) && life_timed(h, ls[j]),
        crate::strip::same_life(ls[j], ms[j]),
        0 <= j < ls.len(),
        t.r.views.len() == t.r.ts.len() + 1,
{
    hide(life_timed);
    let (run, units) = (t.run, t.units);
    assert(over_all(t.r, h) && woven_at_ok(t) && server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && same_lives(ls, ms) && ticks_all(h, ls)
        && life_timed(h, ms[j]) && life_timed(h, ls[j])) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert(crate::strip::same_life(ls[j], ms[j]) && 0 <= j < ls.len()) by {
        reveal(same_lives);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
}

/// What the run is at the clock read `t.at[k]`.
#[verifier::spinoff_prover]
proof fn lemma_held_clock(t: Told, h: Seq<Ev>, cfg: SpecConfig, k: int)
    requires
        over_all(t.r, h),
        woven_at_ok(t),
        server_ok_run(h, cfg, t.run, t.units),
        t.r.views.len() == t.r.ts.len() + 1,
        reads_at(t.r, k),
    ensures
        run_ok(h, cfg, t.run, t.units),
        t.run[t.at[k]] == t.r.views[k],
        clock_next(t.run, t.units, t.at[k]),
        t.run[t.at[k]].hist.len() == pos(t.r, k),
        0 <= pos(t.r, k) < h.len() && h[pos(t.r, k)] is Clock,
{
    hide(server_ok_run);
    hide(run_ok);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_step_in(t.r, h, k);
    lemma_clock_unit(t, h, cfg, k);
    assert(run[i] == v) by {
        reveal(woven_at_ok);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(0 <= n < h.len() && h[n] is Clock && run[i].hist.len() == n) by {
        reveal(over_all);
    }
}

/// The view at the clock read `t.at[k]` is the run's before the unit of that read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_run(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
    ensures
        server_ok_run(h, cfg, t.run, t.units),
        run_ok(h, cfg, t.run, t.units),
        same_lives(ls, ms),
        lives_are(t.run, t.units, ls),
        ticks_all(h, ls),
        life_timed(h, ms[j]) && life_timed(h, ls[j]),
        crate::strip::same_life(ls[j], ms[j]),
        0 <= j < ls.len(),
        t.run[t.at[k]] == t.r.views[k],
        clock_next(t.run, t.units, t.at[k]),
        t.run[t.at[k]].hist.len() == pos(t.r, k),
        0 <= pos(t.r, k) < h.len() && h[pos(t.r, k)] is Clock,
{
    lemma_held_told_of(t, h, cfg, ls, ms, j);
    lemma_held_clock(t, h, cfg, k);
}

/// What the view at the clock read `t.at[k]` is to the run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_view(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
    ensures
        ({
            let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
            &&& server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && ticks_all(h, ls)
            &&& life_timed(h, ms[j]) && life_timed(h, ls[j]) && crate::strip::same_life(ls[j], ms[j]) && 0 <= j < ls.len()
            &&& run[i] == t.r.views[k] && clock_next(run, units, i) && run[i].hist.len() == n && 0 <= n <= h.len()
            &&& until_tick(ms[j], n) matches Some(a) && a == whole_of(run, units, i)[j] && starts(a) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
                && strip(a) == strip(led_of(run, units, i).0.ls[j].acts) && starts(led_of(run, units, i).0.ls[j].acts)
            &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j && 0 <= j < led_of(run, units, i).0.ls.len()
            &&& run[i].slots.contains_key(c)
            &&& same_lives(ls, ms)
        }),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_held_run(t, h, cfg, ls, ms, j, k);
    crate::uses_rest::lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    lemma_view_first(h, cfg, run, units, ls, j, ms[j], n);
}

/// At the view, no datagram of 1200 bytes may go where the client is, by the history until the clock read.
#[verifier::spinoff_prover]
proof fn lemma_held_core(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId,
    x: Addr, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        life_timed(h, ls[j]),
        ms == whole(run, units, ls),
        same_lives(ls, ms),
        life_timed(h, ms[j]),
        crate::strip::same_life(ls[j], ms[j]),
        a == whole_of(run, units, i)[j],
        0 <= j < ls.len(),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        run[i].hist.len() <= h.len(),
        until_tick(ms[j], run[i].hist.len() as int) == Some(a),
        starts(a) && a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        starts(led_of(run, units, i).0.ls[j].acts),
        stayed_till(h, ms[j], a, run[i].hist.len() as int, x),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i].slots[c].q.h3s.conn.v_closes() == 0,
        !run[i].slots[c].q.h3s.conn.v_pn_dry(),
        !validated(h.take(run[i].hist.len() as int), a, x),
        bytes_to(h.take(run[i].hist.len() as int), a, x) + CLOSE_DATAGRAM_MAX <= u64::MAX,
    ensures
        !may_answer(h.take(run[i].hist.len() as int), cfg, ms[j], a),
{
    hide(server_ok_run);
    let z = ms[j];
    crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    let n = run[i].hist.len() as int;
    let g = h.take(n);
    let l = led_of(run, units, i).0.ls[j];
    lemma_view_short(h, cfg, run, units, ls, i, c, j, x);
    lemma_view_within(h, cfg, run, units, ls, i, j, c, z, a);
    lemma_view_came(h, cfg, run, units, ls, i, j, c, x);
    lemma_came_blind(h, cfg, ls[j], z, n as nat, x);
    lemma_bytes_then(h, cfg, z, n, n, x);
    lemma_sent_blind(h, a, x);
    lemma_sent_blind(h, l.acts, x);
    lemma_to_then(h, a, n, x);
    lemma_at_home(h, cfg, z, a, n, x);
    assert(g.len() == n);
    lemma_cannot(g, cfg, z, a, x, tr(run[i].slots[c].q.h3s.conn.paths.paths, 0));
}

/// What may not be answered owes no close.
proof fn lemma_unable(h: Seq<Ev>, cfg: SpecConfig, z: Life, n: int, until: Option<u64>, pk: PacketKind)
    requires
        !may_answer(h.take(n), cfg, z, until_tick(z, n)->0),
    ensures
        !owing(h, cfg, z, n, until, Duty::Close(pk)),
{
    reveal(owing);
}

/// At a clock read that finds the close held back, no datagram of 1200 bytes may go to the client, by the history until then.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_unanswered(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        close_held(t.r.views[k].slots[c].q, h, cfg, ms[j], pos(t.r, k)),
    ensures
        !may_answer(h.take(pos(t.r, k)), cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let g = h.take(n);
    let q = v.slots[c].q;
    let x = choose|x: Addr| #[trigger] stayed_till(h, z, a, n, x) && (hs_taken(q) || bytes_to(g, a, x) + CLOSE_DATAGRAM_MAX <= u64::MAX);
    crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    lemma_view_short(h, cfg, run, units, ls, i, c, j, x);
    lemma_view_unproved(h, cfg, run, units, i, c, z, a, n, x);
    lemma_held_core(h, cfg, run, units, ls, ms, i, j, c, x, a);
}

/// A close that the limit holds back is not owed.
#[verifier::spinoff_prover]
pub proof fn lemma_held_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        close_held(t.r.views[k].slots[c].q, h, cfg, ms[j], pos(t.r, k)),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    lemma_held_unanswered(t, h, cfg, ls, ms, j, c, k);
    lemma_unable(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), pk);
}

/// TLS has said that the handshake is complete.
pub open spec fn tls_done(q: SpecQuicServer) -> bool {
    q.tls.hs.phase is Complete || answers(q.log).contains(SpecTlsEvent::Complete)
}

/// No close is wanted in space `k` of the connection `q`, whether one went or not: 1-RTT's before the handshake is complete, the handshake's
/// spaces once it is, and Initial's once a Handshake packet was taken.
pub open spec fn space_out(q: SpecQuicServer, k: PacketKind) -> bool {
    match k {
        PacketKind::OneRtt => !tls_done(q),
        PacketKind::Handshake => tls_done(q),
        PacketKind::Initial => answers(q.log).contains(SpecTlsEvent::Complete) || hs_got(q.log),
    }
}

/// The statement's TLS, of a slot whose log it tells, is the slot's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tls_is(g: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, z: Life, a: Seq<Act>)
    requires
        slot_told(g, cfg, l, q),
        z.tp == l.tp,
        strip(a) == strip(l.acts),
    ensures
        tls(g, cfg, z, a).0 == q.tls.hs,
        tls(g, cfg, z, a).1 == answers(q.log),
{
    hide(tls_fold);
    hide(tls);
    hide(answers);
    crate::ran::lemma_tls_told(g, cfg, l, q.log);
    crate::strip::lemma_blind_tls(g, cfg, z, l, a);
    crate::strip::lemma_blind_tls(g, cfg, l, l, l.acts);
    lemma_ran_tls(q);
}

/// Where TLS is, is where its calls bring it.
#[verifier::spinoff_prover]
proof fn lemma_ran_tls(q: SpecQuicServer)
    requires
        ran_ok(q.log, q.tls),
    ensures
        tls_fold(q.tls.cfg, q.tls.tp, q.log).0 == q.tls.hs,
        tls_fold(q.tls.cfg, q.tls.tp, q.log).1 == answers(q.log),
{
    hide(tls_fold);
    hide(answers);
    reveal(ran_ok);
}

/// What the statement's TLS and its acts say of a slot whose log it tells: it is done with the space.
#[verifier::spinoff_prover]
proof fn lemma_space_done(g: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, z: Life, a: Seq<Act>, k: PacketKind)
    requires
        slot_told(g, cfg, l, q),
        z.tp == l.tp,
        strip(a) == strip(l.acts),
        space_out(q, k),
    ensures
        k is OneRtt ==> !hs_complete(g, cfg, z, a) && !tls_over(g, cfg, z, a),
        !(k is OneRtt) ==> space_done(g, cfg, z, a, k),
{
    hide(tls);
    hide(answers);
    lemma_tls_is(g, cfg, l, q, z, a);
    if k is Initial && hs_got(q.log) {
        lemma_initial_done(g, cfg, l, q, z, a);
    }
}

/// A Handshake packet was taken: the statement discards Initial.
#[verifier::spinoff_prover]
proof fn lemma_initial_done(g: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, z: Life, a: Seq<Act>)
    requires
        slot_told(g, cfg, l, q),
        strip(a) == strip(l.acts),
        hs_got(q.log),
    ensures
        discarded(g, cfg, z, a, PacketKind::Initial),
{
    assert(told_by(g, cfg.chains, l, q.log));
    crate::home_tally::lemma_hs_told(g, cfg.chains, l, q.log, a);
}

/// Such a space is owed no close.
proof fn lemma_done_unable(h: Seq<Ev>, cfg: SpecConfig, z: Life, n: int, until: Option<u64>, k: PacketKind)
    requires
        ({
            let (g, a) = (h.take(n), until_tick(z, n)->0);
            &&& k is OneRtt ==> !hs_complete(g, cfg, z, a) && !tls_over(g, cfg, z, a)
            &&& !(k is OneRtt) ==> space_done(g, cfg, z, a, k)
        }),
    ensures
        !owing(h, cfg, z, n, until, Duty::Close(k)),
{
    reveal(owing);
}

/// No close is owed in such a space, at any clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_space_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        space_out(t.r.views[k].slots[c].q, pk),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    let l = led_of(run, units, i).0.ls[j];
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let q = v.slots[c].q;
    crate::uses_close::lemma_grew_life(h, cfg, run, units, ls, i, j);
    assert(z.tp == l.tp) by {
        reveal(crate::strip::same_life);
    }
    crate::owed::lemma_slot_known(h, cfg, run, units, i, c);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i);
    assert(slot_told(run[i].hist, cfg, l, q)) by {
        reveal(crate::owed::known);
    }
    assert(run[i].hist == h.take(n)) by {
        crate::home_tally::lemma_hist_in(h, cfg, run, units, i);
        assert(run[i].hist =~= h.take(n));
    }
    lemma_space_done(h.take(n), cfg, l, q, z, a, pk);
    lemma_done_unable(h, cfg, z, n, timer_of(v, c), pk);
}



/// One of the `Sent` acts is among `sents`.
proof fn lemma_among_sents(a: Seq<Act>, i: int) -> (n: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
    ensures
        0 <= n < sents(a).len(),
        sents(a)[n] == a[i]->Sent_ps,
    decreases a.len(),
{
    if i == a.len() - 1 {
        sents(a).len() - 1
    } else {
        lemma_among_sents(a.drop_last(), i)
    }
}

/// Loss recovery's acts send nothing.
proof fn lemma_sents_stripped(a: Seq<Act>)
    ensures
        sents(strip(a)) == sents(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_sents_stripped(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

/// TLS's answers only grow with the acts.
pub(crate) proof fn lemma_tls_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, lv: Level)
    requires
        0 <= i <= a.len(),
    ensures
        tls_messages(tls(h, cfg, l, a.take(i)).1, lv).len() <= tls_messages(tls(h, cfg, l, a).1, lv).len(),
    decreases a.len() - i,
{
    hide(tls::server::spec_on_crypto);
    if i < a.len() {
        lemma_tls_grows(h, cfg, l, a.drop_last(), i, lv);
        assert(a.drop_last().take(i) =~= a.take(i));
        let (s, ev, stop) = tls(h, cfg, l, a.drop_last());
        let after = tls(h, cfg, l, a).1;
        assert(ev.is_prefix_of(after));
        lemma_messages_grow(ev, after, lv);
    } else {
        assert(a.take(i) =~= a);
    }
}

proof fn lemma_messages_grow(a: Seq<SpecTlsEvent>, b: Seq<SpecTlsEvent>, lv: Level)
    requires
        a.is_prefix_of(b),
    ensures
        tls_messages(a, lv).len() <= tls_messages(b, lv).len(),
    decreases b.len(),
{
    if a.len() < b.len() {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_messages_grow(a, b.drop_last(), lv);
    } else {
        assert(a =~= b);
    }
}

/// A connection that sent a close, but none in a Handshake packet, before its handshake was done, sent no Handshake packet and
/// never showed its keys.
#[verifier::spinoff_prover]
proof fn lemma_no_handshake(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        has_close(q.h3s.conn.out_log),
        !closed_in(q.h3s.conn, PacketKind::Handshake),
        !tls_done(q),
    ensures
        !handshake_sent(q.h3s.conn.out_log),
        !quic::conn::keys_shown(q.h3s.conn),
{
    let v = q.h3s.conn;
    assert(quic::api::conn::conn_inv(v) && quictls::api_spec::qs_tls::done_told(v, answers(q.log))) by {
        reveal(crate::dropped::slot_sound);
    }
    assert(quic::api_spec::held::close_hs(v)) by {
        reveal(hs_logged);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    if handshake_closed(v.out_log) {
        let (n, x, m) = choose|n: int, x: int, m: int| #![trigger v.out_log[n].packets[x].frames[m]]
            0 <= n < v.out_log.len() && 0 <= x < v.out_log[n].packets.len() && v.out_log[n].packets[x].kind is Handshake && 0 <= m
                < v.out_log[n].packets[x].frames.len() && v.out_log[n].packets[x].frames[m] is ConnectionClose;
        assert(v.v_out_log()[n].packets[x].frames[m] is ConnectionClose);
    }
    if v.live.complete {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
        reveal(quictls::api_spec::qs_tls::done_told);
    }
}

/// So the statement's acts offered the client no Handshake keys.
#[verifier::spinoff_prover]
proof fn lemma_none_offered(g: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, z: Life, a: Seq<Act>)
    requires
        sents(l.acts) == q.h3s.conn.v_out_log().map_values(|d: SpecOutDatagram| d.packets),
        z.tp == l.tp,
        strip(a) == strip(l.acts),
        forall|n: int| !(#[trigger] crate::flown::hello_sent(g, cfg, l, n)),
        !handshake_sent(q.h3s.conn.out_log),
    ensures
        !hs_offered(g, cfg, z, a),
{
    hide(tls);
    assert forall|i: int, j: int| #![trigger a[i]->Sent_ps[j]] 0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() implies
        !(a[i]->Sent_ps[j].kind is Handshake) && !(a[i]->Sent_ps[j].kind is Initial
        && tls_messages(tls(g, cfg, z, a.take(i)).1, Level::Handshake).len() > 0 && exists|m: int|
        0 <= m < a[i]->Sent_ps[j].frames.len() && #[trigger] a[i]->Sent_ps[j].frames[m] is Crypto) by {
        if a[i]->Sent_ps[j].kind is Handshake {
            let n = lemma_among_sents(a, i);
            lemma_sents_stripped(a);
            lemma_sents_stripped(l.acts);
            let log = q.h3s.conn.v_out_log();
            assert(sents(strip(a)) == sents(strip(l.acts)));
            assert(sents(a) == sents(l.acts));
            assert(log.map_values(|d: SpecOutDatagram| d.packets)[n] == log[n].packets);
            assert(log[n].packets == a[i]->Sent_ps);
            assert(log[n].packets[j].kind is Handshake);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
            assert(q.h3s.conn.out_log[n].packets[j].kind is Handshake);
        }
        if a[i]->Sent_ps[j].kind is Initial && tls_messages(tls(g, cfg, z, a.take(i)).1, Level::Handshake).len() > 0 && exists|m: int|
            0 <= m < a[i]->Sent_ps[j].frames.len() && #[trigger] a[i]->Sent_ps[j].frames[m] is Crypto {
            let m = choose|m: int| 0 <= m < a[i]->Sent_ps[j].frames.len() && #[trigger] a[i]->Sent_ps[j].frames[m] is Crypto;
            let n = crate::strip::lemma_place(l.acts, a, i);
            crate::strip::lemma_blind_tls(g, cfg, z, l, a.take(i));
            crate::strip::lemma_blind_tls(g, cfg, l, l, l.acts.take(n));
            crate::flown::lemma_is_hello(g, cfg, l, n, j, m);
        }
    }
}

/// At a clock read, a connection that sent a close, none in a Handshake packet, owes none in one before its handshake is done.
#[verifier::spinoff_prover]
pub proof fn lemma_closed_unoffered(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        has_close(t.r.views[k].slots[c].q.h3s.conn.out_log),
        !closed_in(t.r.views[k].slots[c].q.h3s.conn, PacketKind::Handshake),
        !space_out(t.r.views[k].slots[c].q, PacketKind::Handshake),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(PacketKind::Handshake)),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    let l = led_of(run, units, i).0.ls[j];
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let q = v.slots[c].q;
    crate::uses_close::lemma_grew_life(h, cfg, run, units, ls, i, j);
    assert(z.tp == l.tp) by {
        reveal(crate::strip::same_life);
    }
    crate::owed::lemma_slot_known(h, cfg, run, units, i, c);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i);
    assert(slot_told(run[i].hist, cfg, l, q)) by {
        reveal(crate::owed::known);
    }
    assert(run[i].hist == h.take(n)) by {
        crate::home_tally::lemma_hist_in(h, cfg, run, units, i);
        assert(run[i].hist =~= h.take(n));
    }
    lemma_slot_sound_at(h, cfg, run, units, i, c);
    assert(crate::dropped::slot_sound(q));
    assert(sents(l.acts) == sent_log(q)) by {
        reveal(crate::owed::known);
    }
    assert(!tls_done(q)) by {
        reveal(space_out);
    }
    lemma_no_handshake(q);
    crate::flown::lemma_unshown_no_hello(h, cfg, run, units, i, c);
    lemma_none_offered(h.take(n), cfg, l, q, z, a);
    lemma_unoffered(h, cfg, z, n, timer_of(v, c));
}

/// A slot's invariants at a view where the clock is read.
#[verifier::spinoff_prover]
proof fn lemma_slot_sound_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
    ensures
        crate::dropped::slot_sound(run[i].slots[c].q),
{
    hide(server_ok_run);
    crate::uses_initial::lemma_view_sound(h, cfg, run, units, i, c);
}

/// No close in a Handshake packet is owed where none was offered.
proof fn lemma_unoffered(h: Seq<Ev>, cfg: SpecConfig, z: Life, n: int, until: Option<u64>)
    requires
        !hs_offered(h.take(n), cfg, z, until_tick(z, n)->0),
    ensures
        !owing(h, cfg, z, n, until, Duty::Close(PacketKind::Handshake)),
{
    reveal(owing);
}

} // verus!
