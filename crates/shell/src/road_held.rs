//! Two parts of `road_upto`'s road step: at every view a connection holds its active path (`lemma_hold_upto`), and a connection's
//! first unit leaves it on the path its datagram came from (`lemma_born_road`). A module of its own: beside the clock's lemmas
//! these made `road_upto::lemma_tick_failed` fail on two seeds.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::{qs_step::*, qs_view::{SpecQuicServer, SpecRand}};
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::{lemma_feds_reset, lemma_feds_shell};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;

use quictls::api_spec::qs_view::qs_paths_same;
#[cfg(verus_keep_ghost)]
use crate::exact::*;
use crate::gone_idle::lemma_strip_head;
use crate::gone_paths::{open_one, rtts_at};
use crate::home::{homebody, lemma_home_path};
use crate::home_rtt::{at_home, stayed};
use crate::home_unit::acts_as;
use crate::idled::{idled_at, lemma_idled};
use crate::judged_run::*;
use crate::pathed::*;
use crate::strip::*;
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use crate::home_full::{goes_on, lemma_on_woven, puts_all, steps_all};
#[cfg(verus_keep_ghost)]
use crate::heard_step::act_of;
use quic::datagram::PathId;
use crate::lives::*;
use crate::master::*;
use crate::pathed::road;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::route::{ConnId, SpecRoute};
use crate::road_upto::*;


verus! {

// ---- the active path is held ------------------------------------------------------------------------------------------

/// The slot's connection holds its active path.
pub open spec fn holds_active(q: SpecQuicServer) -> bool {
    q.h3s.conn.paths.paths.has(q.h3s.conn.paths.paths.active_spec())
}

proof fn lemma_lawful_active(c: quic::api_spec::conn_view::SpecConn)
    requires
        quic::api_spec::conn_fed::trs_lawful(c),
    ensures
        c.paths.paths.has(c.paths.paths.active_spec()),
{
    reveal(quic::api_spec::conn_fed::trs_lawful);
    c.paths.paths.lemma_wf();
}

/// Each call that the shell drives leaves a connection that holds its active path.
#[verifier::spinoff_prover]
proof fn lemma_receive_active(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        holds_active(new),
{
    reveal(receive_step);
    lemma_lawful_active(new.v_conn_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_accept_active(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        holds_active(new),
{
    reveal(accepted_ok);
    lemma_lawful_active(new.v_conn_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_active(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        holds_active(new),
{
    reveal(transmit_step);
    lemma_lawful_active(new.v_conn_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_timeout_active(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        holds_active(new),
{
    reveal(timeout_step);
    lemma_lawful_active(new.v_conn_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_pump_active(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        holds_active(new),
{
    reveal(pump_step);
    lemma_lawful_active(new.v_conn_spec());
}

/// Every slot's connection holds its active path.
pub open spec fn all_hold(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> holds_active(s.slots[c].q)
}

proof fn lemma_kept_active(a: SpecQuicServer, b: SpecQuicServer)
    requires
        holds_active(a),
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
    ensures
        holds_active(b),
{
}

/// The shell's own calls on a connection keep its paths.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_moved_active(a: SpecQuicServer, b: SpecQuicServer)
    requires
        holds_active(a),
        shell_moved(a, b),
    ensures
        holds_active(b),
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    let resp = arbitrary::<h3::message::SpecResponse>();
    let (ok, okb) = (Ok::<(), quic::h3_server_api::SendError>(()), Ok::<usize, quic::h3_server_api::SendError>(0));
    let e = Seq::<u8>::empty();
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
        lemma_feds_shell(a, b, out, 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else if quictls::api::qs_retire_step(a, b) || quictls::api::qs_count_step(a, b) {
        lemma_feds_shell(a, b, Seq::empty(), 0, resp, e, true, Seq::empty(), ok, okb, 0);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_feds_shell(a, b, Seq::empty(), id, resp, e, fin, ev, r, okb, 0);
    }
    lemma_kept_active(a, b);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_part_active(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        holds_active(a),
        part_step(a, end, now, b),
    ensures
        holds_active(b),
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    let ev = if exists|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev) {
        choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev)
    } else {
        Seq::empty()
    };
    lemma_feds_shell(a, b, Seq::empty(), 0, arbitrary(), Seq::empty(), true, ev, Ok(()), Ok(0), now);
    lemma_kept_active(a, b);
}

/// Slot `c` moved, to one that holds its active path; the others stayed.
proof fn lemma_hold_one(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        all_hold(old),
        units_frame(old, new, Some(c)),
        new.slots.contains_key(c) ==> holds_active(new.slots[c].q),
    ensures
        all_hold(new),
{
    assert forall|d: ConnId| #[trigger] new.slots.contains_key(d) implies holds_active(new.slots[d].q) by {
        if d != c {
            assert(old.slots.contains_key(d));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_hold_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        all_hold(old),
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        all_hold(new),
{
    if new.slots == old.slots {
        return;
    }
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_receive_active(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_hold_one(old, new, c);
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                    && new.slots[c].addrs == Map::empty().insert(0, from) && units_frame(old, new, Some(c));
            lemma_accept_active(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, new.slots[c].q, ev);
            lemma_hold_one(old, new, c);
        },
        SpecRoute::Reset(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_feds_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            assert(old.slots.contains_key(c));
            lemma_kept_active(old.slots[c].q, new.slots[c].q);
            lemma_hold_one(old, new, c);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_hold_transmit(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        all_hold(old),
        sent_ok(old, c, now, new),
    ensures
        all_hold(new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    if k > 0 && chain[k + 1] == chain[k] {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k - 1));
        lemma_transmit_active(chain[k - 1], now, chain[k - 1 + 1], Some(paths[k - 1]), ev_data(new.hist[old.hist.len() + k - 1]));
    } else {
        lemma_transmit_active(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    lemma_hold_one(old, new, c);
}

/// Telling a connection of a reset token moves no path (`Unit::Told`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reset_paths(a: SpecQuicServer, tail: Seq<u8>, now: u64, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        quictls::api::qs_reset_step(a, tail, now, b, ev),
    ensures
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
        qs_paths_same(a, b),
{
    reveal(quictls::api::qs_reset_step);
    let m = choose|m: quic::api_spec::h3s_view::SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_reset_candidate(a.h3s.conn, m.conn, tail, now)
        && quic::api_spec::h3s_compose::h3s_conn_only(a.h3s, m) && quic::api_spec::h3s_compose::h3s_step_pump(m, b.h3s, Seq::empty(), ev);
    reveal(quic::api_spec::h3s_compose::h3s_step_pump);
}

/// One unit of the server's work.
#[verifier::spinoff_prover]
pub proof fn lemma_hold_step(old: SpecServer, u: Unit, new: SpecServer)
    requires
        all_hold(old),
        unit_step(old, u, new),
    ensures
        all_hold(new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_hold_datagram(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev)
                    && units_frame(old, new, Some(c));
            lemma_timeout_active(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
            lemma_hold_one(old, new, c);
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog)
                    && units_frame(old, new, Some(c));
            lemma_pump_active(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_hold_one(old, new, c);
        },
        Unit::Transmit { slot, now } => lemma_hold_transmit(old, slot, now, new),
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                assert(old.slots.contains_key(c));
                lemma_moved_active(old.slots[c].q, new.slots[c].q);
            }
            lemma_hold_one(old, new, c);
        },
        Unit::Part { c, end, now } => {
            assert(old.slots.contains_key(c));
            lemma_part_active(old.slots[c].q, end, now, new.slots[c].q);
            lemma_hold_one(old, new, c);
        },
        Unit::Told { c, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_reset_paths(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_kept_active(old.slots[c].q, new.slots[c].q);
            lemma_hold_one(old, new, c);
        },
        Unit::Observe { .. } | Unit::Deferred { .. } | Unit::Dropped { .. } => {
            assert(new.slots == old.slots);
        },
    }
}

/// At every view of a run, each connection holds its active path.
pub proof fn lemma_hold_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        all_hold(run[k]),
    decreases k,
{
    if k > 0 {
        lemma_hold_upto(h, cfg, run, units, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k - 1 + 1]));
        lemma_hold_step(run[k - 1], units[k - 1], run[k]);
    }
}

// ---- a connection's first unit ----------------------------------------------------------------------------------------

/// Nothing `y` did was at an address but `x`: it sent nothing, forgot no path, and what it opened came from `x`.
pub open spec fn from_one(h: Seq<Ev>, y: Act, x: Addr) -> bool {
    &&& !(y is Sent) && !(y is Dropped) && !(y is Path)
    &&& y matches Act::Opened { at, .. } ==> ev_peer(h[at]) == x
    &&& y matches Act::Refused { at, .. } ==> ev_peer(h[at]) == x
}

#[verifier::opaque]
pub open spec fn all_from(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    forall|i: int| 0 <= i < a.len() ==> from_one(h, #[trigger] a[i], x)
}

proof fn lemma_from_take(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        all_from(h, a, x),
        0 <= n <= a.len(),
    ensures
        all_from(h, a.take(n), x),
{
    reveal(all_from);
    assert forall|i: int| 0 <= i < a.take(n).len() implies from_one(h, #[trigger] a.take(n)[i], x) by {
        assert(a.take(n)[i] == a[i]);
    }
}

/// Acts that send nothing send no challenge, so none is answered.
proof fn lemma_none_answered(h: Seq<Ev>, a: Seq<Act>, to: Addr, full: bool)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        !answered_in(h, a, to, full),
{
    reveal(answered_in);
    assert forall|i: int| 0 <= i <= a.len() implies (#[trigger] asks_sent_to(h, a.take(i), to)).len() == 0 by {
        lemma_none_asked(h, a.take(i), to);
    }
}

proof fn lemma_none_asked(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        asks_sent_to(h, a, to).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !((#[trigger] a.drop_last()[i]) is Sent) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_none_asked(h, a.drop_last(), to);
        assert(!(a[a.len() - 1] is Sent));
    }
}

/// Only `x` is validated.
#[verifier::spinoff_prover]
proof fn lemma_one_valid(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    requires
        all_from(h, a, x),
        validated(h, a, y),
    ensures
        y == x,
{
    reveal(all_from);
    assert(crate::amps::no_drop(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
            assert(from_one(h, a[i], x));
        }
    }
    crate::amps::lemma_since_all(a, y);
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
        assert(from_one(h, a[i], x));
    }
    lemma_none_answered(h, a, y, false);
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == y);
    assert(from_one(h, a[i], x));
}

proof fn lemma_one_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        all_from(h, a, x),
    ensures
        last_valid(h, cfg, l, a, n) matches Some(y) ==> y == x,
    decreases n,
{
    if 0 < n <= a.len() {
        lemma_one_last(h, cfg, l, a, (n - 1) as nat, x);
        lemma_from_take(h, a, n as int, x);
        assert forall|y: Addr| #![trigger validated_by(h, a, n, y)] #![trigger heard_at(h, a, n, y)] validated_by(h, a, n, y) || heard_at(h, a, n, y) implies y == x by {
            reveal(heard_at);
            reveal(validated_by);
            assert(validated(h, a.take(n as int), y));
            lemma_one_valid(h, a.take(n as int), x, y);
        }
    }
}

/// So the path the connection is on is to `x`.
#[verifier::spinoff_prover]
proof fn lemma_one_current(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        all_from(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
    ensures
        current_path(h, cfg, l, a) == x,
    decreases a.len(),
{
    assert(from_one(h, a[a.len() - 1], x) && from_one(h, a[0], x)) by {
        reveal(all_from);
    }
    if a.len() > 1 {
        let b = a.drop_last();
        assert(b =~= a.take(a.len() - 1));
        lemma_from_take(h, a, a.len() - 1, x);
        assert(b[0] == a[0]);
        lemma_one_current(h, cfg, l, b, x);
        lemma_one_last(h, cfg, l, a, a.len(), x);
    }
}

/// The log of a first datagram, which came from `x`.
proof fn lemma_log_from(h: Seq<Ev>, log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, x: Addr)
    requires
        ev_peer(h[at]) == x,
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> from_one(h, #[trigger] log_acts(log, n, k, at, r, m)[v], x),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_from(h, log, n, k - 1, at, r, m, x);
        let ys = log_acts(log, n, k - 1, at, r, m);
        assert forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() implies from_one(h, #[trigger] log_acts(log, n, k, at, r, m)[v], x) by {
            if v < ys.len() {
                assert(log_acts(log, n, k, at, r, m)[v] == ys[v]);
            } else {
                assert(log_acts(log, n, k, at, r, m)[v] == act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m)));
            }
        }
    }
}

/// The acts of a first unit, woven into the steps of a recovery that has numbered nothing, are at `x`.
#[verifier::spinoff_prover]
proof fn lemma_woven_from(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, xs: Seq<Act>, x: Addr)
    requires
        crate::paths_born::all_still(r),
        forall|v: int| 0 <= v < xs.len() ==> from_one(h, #[trigger] xs[v], x),
    ensures
        all_from(h, woven(r, m, tx, 0, Seq::empty(), xs), x),
{
    let q = |y: Act| from_one(h, y, x);
    assert(steps_all(r, m, 0, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| 0 <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            assert(crate::paths_born::still(r.steps[v].act));
            assert(step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m) =~= Seq::<Act>::empty());
        }
    }
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !crate::strip::is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(from_one(h, xs[i], x));
        }
    }
    lemma_on_woven(r, m, tx, 0, Seq::empty(), xs, q);
    let a = woven(r, m, tx, 0, Seq::empty(), xs);
    reveal(goes_on);
    reveal(all_from);
    assert forall|i: int| 0 <= i < a.len() implies from_one(h, #[trigger] a[i], x) by {
        assert(q(a[i]));
    }
}

/// The one unit that makes a slot received the datagram of a new connection.
#[verifier::spinoff_prover]
proof fn lemma_born_slot(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        u is Datagram,
        new.hist == old.hist.push(Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
        new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(new.slots != old.slots);
            match shell_route(old, d, from) {
                SpecRoute::NewInitial => {
                    assert(accepted(old, d, from, now, rnd, new));
                    let (e, tp, ev) = choose|e: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                        new.slots.contains_key(e) && !old.slots.contains_key(e) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[e].q), ev)
                            && new.slots[e].addrs == Map::empty().insert(0, from) && units_frame(old, new, Some(e));
                    assert(e == c);
                },
                SpecRoute::Existing(e) => {
                    assert(old.slots.contains_key(e));
                },
                SpecRoute::Reset(e) => {
                    assert(old.slots.contains_key(e));
                },
                _ => {},
            }
        },
        Unit::Transmit { slot, now } => {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
        },
        _ => {},
    }
}

proof fn lemma_unit_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        run.len() == units.len() + 1,
{
    assert(unit_ok(run[i], units[i], run[i + 1]));
}

proof fn lemma_peer_at(h: Seq<Ev>, s: Seq<Ev>, now: u64, from: Addr, d: Seq<u8>)
    requires
        s.push(Ev::Recv { now, from, bytes: d }).is_prefix_of(h),
    ensures
        h.len() > s.len(),
        ev_peer(h[s.len() as int]) == from,
{
    let t = s.push(Ev::Recv { now, from, bytes: d });
    assert(t[s.len() as int] == h[s.len() as int]);
}

proof fn lemma_born_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
    ensures
        run[i + 1].slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, units[i]->Datagram_from),
        h.len() > run[i].hist.len(),
        ev_peer(h[run[i].hist.len() as int]) == units[i]->Datagram_from,
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_unit_of(h, cfg, run, units, i);
    lemma_born_slot(old, u, new, c);
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    lemma_peer_at(h, old.hist, u->Datagram_now, u->Datagram_from, u->Datagram_d);
}

/// A connection's first unit leaves it on the path its datagram came from.
#[verifier::spinoff_prover]
/// The log of a first datagram from `x`, and what HTTP/3 said after it.
proof fn lemma_first_xs(h: Seq<Ev>, log: Seq<TlsCall>, n: int, r: int, ss: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        ev_peer(h[n]) == x,
        xs =~= log_acts(log, 1, log.len() as int, n, r, 0) + ss,
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
    ensures
        forall|v: int| 0 <= v < xs.len() ==> from_one(h, #[trigger] xs[v], x),
{
    let ys = log_acts(log, 1, log.len() as int, n, r, 0);
    lemma_log_from(h, log, 1, log.len() as int, n, r, 0, x);
    assert forall|v: int| 0 <= v < xs.len() implies from_one(h, #[trigger] xs[v], x) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
            assert(crate::h3_told::is_said(ss[v - ys.len()]));
        }
    }
}

/// The slot holds the address of its first path, `x`, and no other.
#[verifier::opaque]
pub open spec fn only_first(m: Map<PathId, Addr>, x: Addr) -> bool {
    m == Map::<PathId, Addr>::empty().insert(0, x)
}

/// A new slot's recovery has numbered nothing, and its life has its log's acts and what HTTP/3 said.
#[verifier::spinoff_prover]
proof fn lemma_born_still(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (ss: Seq<Act>)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        acts_as(w2, acts_next(old, u, new, w)),
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
        ({
            let q = new.slots[c].q;
            &&& u is Datagram
            &&& crate::paths_born::all_still(q.h3s.conn.ld)
            &&& w2.who[c] == w.ls.len() && w2.who[c] < w2.ls.len()
            &&& w2.ls[w2.who[c]].acts == log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0) + ss
        }),
{
    let q = new.slots[c].q;
    let r = q.h3s.conn.ld;
    let ss = crate::home_rtt::lemma_born_acts(old, u, new, w, w2, c);
    let o = crate::home_rtt::lemma_accept_says(old, u, new, c);
    crate::paths_born::lemma_log_still(o, r, q.log, 1, u->Datagram_now);
    ss
}

/// A connection's first unit: its whole acts are those it put into its life, woven into its recovery's steps.
#[verifier::spinoff_prover]
proof fn lemma_born_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_one(run, units, i + 1, c),
    ensures
        run.len() == units.len() + 1,
        unit_ok(run[i], units[i], run[i + 1]),
        run[i + 1].slots.contains_key(c) && !run[i].slots.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i + 1).0.who.contains_key(c),
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
        whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]] == woven(run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs, units[i] is Transmit, 0, Seq::empty(),
            led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts.skip(0)),
{
    hide(server_ok_run);
    lemma_unit_of(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
        reveal(starts_at);
    }
    assert(!on_road(old, new, c));
}

/// The whole acts of a connection's first unit: its log's and what HTTP/3 said, woven into a recovery that has numbered nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_one(run, units, i + 1, c),
    ensures
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let q = new.slots[c].q;
            let (r, m) = (q.h3s.conn.ld, new.slots[c].addrs);
            let j = led_of(run, units, i + 1).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(0);
            &&& run.len() == units.len() + 1
            &&& new.slots.contains_key(c) && !old.slots.contains_key(c)
            &&& led_of(run, units, i + 1).0.who.contains_key(c)
            &&& crate::paths_born::all_still(r)
            &&& xs =~= log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0) + ss
            &&& whole_of(run, units, i + 1)[j] == woven(r, m, u is Transmit, 0, Seq::empty(), xs)
        }),
{
    hide(server_ok_run);
    lemma_born_whole(h, cfg, run, units, i, c);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let ss = lemma_born_still(old, u, new, w, w2, c);
    ss
}

/// What a connection's first unit did, it did at the address its datagram came from.
#[verifier::spinoff_prover]
proof fn lemma_born_all_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_one(run, units, i + 1, c),
    ensures
        all_from(h, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], units[i]->Datagram_from),
        run.len() == units.len() + 1,
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        only_first(run[i + 1].slots[c].addrs, units[i]->Datagram_from),
{
    hide(server_ok_run);
    reveal(only_first);
    let ss = lemma_born_woven(h, cfg, run, units, i, c);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w2 = led_of(run, units, i + 1).0;
    let j = w2.who[c];
    let q = new.slots[c].q;
    let (r, m) = (q.h3s.conn.ld, new.slots[c].addrs);
    let n = old.hist.len() as int;
    let from = u->Datagram_from;
    lemma_born_from(h, cfg, run, units, i, c);
    assert(m =~= Map::<PathId, Addr>::empty().insert(0, from));
    let xs = w2.ls[j].acts.skip(0);
    lemma_first_xs(h, q.log, n, draw_ix(old.hist), ss, xs, from);
    lemma_woven_from(h, r, m, u is Transmit, xs, from);
}

/// A life's first act took up a datagram.
#[verifier::spinoff_prover]
proof fn lemma_life_head(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            a.len() > 0 && (a[0] is Opened || a[0] is Refused)
        }),
{
    hide(server_ok_run);
    crate::slept::lemma_read_seen(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (a, b) = (whole_of(run, units, k)[j], w.ls[j].acts);
    assert(0 <= j < w.ls.len()) by {
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    assert(b.len() > 0 && starts(b)) by {
        assert(ticks_ok(run[k].hist, w.ls[j]));
    }
    assert(starts(a) && strip(a) == strip(b)) by {
        reveal(wholes);
    }
    crate::strip::lemma_strip_len(a);
    crate::strip::lemma_strip_len(b);
    lemma_first_of(h, run, units, k, c, a);
}

/// On the slot's acts the connection is on the path to `x`.
#[verifier::opaque]
pub open spec fn heads_to(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> bool {
    let j = led_of(run, units, k).0.who[c];
    current_path(h, cfg, ls[j], whole_of(run, units, k)[j]) == x
}

/// The road view of a slot with its first address only, on whose acts the connection is on the path there.
#[verifier::spinoff_prover]
proof fn lemma_road_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run.len() == units.len() + 1,
        only_first(run[k].slots[c].addrs, x),
        heads_to(h, cfg, ls, run, units, k, c, x),
    ensures
        road_view(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    reveal(only_first);
    reveal(heads_to);
    lemma_hold_upto(h, cfg, run, units, k);
    assert(holds_active(run[k].slots[c].q));
    lemma_active_address(h, cfg, run, units, k, c);
    assert(run[k].slots[c].q.h3s.conn.paths.paths.active_spec() == 0);
    reveal(road_view);
}

pub proof fn lemma_born_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_one(run, units, i + 1, c),
    ensures
        road_view(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    hide(run_ok);
    let x = units[i]->Datagram_from;
    let j = led_of(run, units, i + 1).0.who[c];
    let a = whole_of(run, units, i + 1)[j];
    lemma_born_all_from(h, cfg, run, units, i, c);
    lemma_life_head(h, cfg, run, units, i + 1, c);
    lemma_one_current(h, cfg, ls[j], a, x);
    assert(heads_to(h, cfg, ls, run, units, i + 1, c, x)) by {
        reveal(heads_to);
    }
    lemma_road_first(h, cfg, ls, run, units, i + 1, c, x);
}

} // verus!
