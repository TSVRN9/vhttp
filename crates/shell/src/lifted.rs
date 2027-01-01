//! The clauses of the master theorem (`master::accounts`) that the server's own lives keep, each by the name it has there
//! (`accounts_proved`). `story::accounted_by` says whose lives they are; each lemma here goes from a clause of its run to the clause
//! of the lives (docs/areas/cl-lift.md).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::drawn::{lemma_drawn_later, lemma_rnd_ids, id_drawn};
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::named::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::taken::{has_room, lemma_added, sent_by};
#[cfg(verus_keep_ghost)]
use crate::refusal::refusal_of;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet, token_check};
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid};
use quictls::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::qs_rand_cids;

verus! {

// =====================================================================================================================
// B11: every datagram sent has its cause
// =====================================================================================================================

/// The life of the slot a transmit unit served, after it: its datagrams are its next acts.
pub proof fn lemma_sent_step(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        old.slots.contains_key(u->Transmit_slot),
    ensures
        ({
            let (c, w2) = (u->Transmit_slot, led_next(old, u, new, p, r).0);
            let j = r.0.who[c];
            &&& 0 <= j < r.0.ls.len() && w2.ls.len() == r.0.ls.len()
            &&& w2.ls[j].acts == r.0.ls[j].acts + sent_acts(
                old.hist.len() as int,
                old.slots[c].q,
                new.slots[c].q,
                new.hist.len() - old.hist.len(),
                crate::sealed::unit_gens(old, c, u->Transmit_now, new),
            )
        }),
{
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
    let c = u->Transmit_slot;
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
    assert(r.0.who.contains_key(c));
}

/// A connection's datagram is an act of its life.
#[verifier::spinoff_prover]
proof fn lemma_lift_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Transmit,
        run[k].hist.len() <= at < run[k + 1].hist.len(),
        sent_by(run[k], units[k], run[k + 1], at),
    ensures
        sent_by_life(ls, at),
{
    hide(server_ok_run);
    let (old, new, r) = (run[k], run[k + 1], led_of(run, units, k));
    let c = units[k]->Transmit_slot;
    lemma_led_step(h, cfg, run, units, k);
    lemma_sent_step(old, units[k], new, place_of(run, units, k), r);
    let j = r.0.who[c];
    let n = old.hist.len() as int;
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n, crate::sealed::unit_gens(old, c, units[k]->Transmit_now, new));
    lemma_grown_since(h, cfg, run, units, ls, k + 1, j);
    lemma_act_there(ls, j, r.0.ls[j].acts, xs, at - n, at);
}

/// A life at view `k` is the beginning of the one it is in the end.
proof fn lemma_grown_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        0 <= j < ls.len(),
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(ls[j].acts),
{
    hide(server_ok_run);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    reveal(later);
    assert(life_grows(led_of(run, units, k).0.ls[j], ls[j]));
}

/// Act `i` of `xs`, which life `j` did after `a`.
proof fn lemma_act_there(ls: Seq<Life>, j: int, a: Seq<Act>, xs: Seq<Act>, i: int, at: int)
    requires
        0 <= j < ls.len(),
        (a + xs).is_prefix_of(ls[j].acts),
        0 <= i < xs.len(),
        takes(xs[i], at),
    ensures
        sent_by_life(ls, at),
{
    let m = a.len() + i;
    assert((a + xs)[m] == xs[i]);
    assert(ls[j].acts.take((a + xs).len() as int)[m] == xs[i]);
    assert(takes(ls[j].acts[m], at));
}

/// The new connection ID of a Retry is of its turn's draw.
proof fn lemma_retry_drew(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, h: Seq<Ev>, at: int)
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        !(route_spec(old.route, d) is Existing),
        old.hist.is_prefix_of(h),
        old.hist.len() <= at < h.len(),
        forall|i: int| old.hist.len() <= i <= at ==> !(#[trigger] h[i] is Clock),
    ensures
        drawn_now(h, at, Use::Id, retry_scid(rnd)),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let (x, c) = (old.hist, retry_scid(rnd));
    assert(rnd_taken(old, d, rnd));
    let q = choose|q: int| #[trigger] work_drew(x, q, rnd);
    let (p1, p2) = choose|p1: Seq<u8>, p2: Seq<u8>| half_at(x, q, false, p1) && #[trigger] drawn_pool(p2, p1) && rnd == crate::io::rand_of(p2);
    crate::drawn::lemma_half(x, q, false, p1);
    crate::drawn::lemma_work_cid(p2, 0);
    crate::drawn::lemma_range_drawn(x, q, false, p1, p2, 0);
    assert(qs_rand_cids(rnd)[0] =~= c);
    assert(exists|o: int| #[trigger] drawn_at(x, x.len() as int, Use::Id, c, q, o));
    let o = choose|o: int| #[trigger] drawn_at(x, x.len() as int, Use::Id, c, q, o);
    assert(half_at(x, q, false, p1));
    assert(q > 0 && x[q - 1] is Clock);
    if q == 1 {
        assert(false);
    }
    assert forall|i: int| q - 1 < i <= at implies !(#[trigger] h[i] is Clock) by {
        if i < x.len() {
            assert(h[i] == x[i]);
        }
    }
    assert(h[q - 1] == x[q - 1] && h[q] == x[q]);
    crate::came::lemma_tick_at(h, q - 1, q);
    crate::came::lemma_tick_at(h, q - 1, at);
    assert(drawn_at(h, at, Use::Id, c, q, o));
}

/// What the two events of a datagram unit that answered with no connection are in the whole history.
pub open spec fn answered(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, at: int) -> bool {
    &&& at == old.hist.len() + 1 && at < h.len()
    &&& old.hist.is_prefix_of(h)
    &&& h[at - 1] == (Ev::Recv { now, from, bytes: d })
    &&& h[at] is Sent && ev_peer(h[at]) == from
}

proof fn lemma_retry_is(h: Seq<Ev>, cfg: SpecConfig, at: int, c: Seq<u8>, scid: Seq<u8>)
    requires
        at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1]) && ev_data(h[at]).len() <= ev_data(h[at - 1]).len(),
        ev_data(h[at - 1]).len() >= MIN_INITIAL_DATAGRAM && token_in(h, cfg, at - 1) is NotOurs,
        initial_of(ev_data(h[at - 1])) is Some && initial_of(ev_data(h[at - 1]))->Some_0.1 == scid,
        drawn_now(h, at, Use::Id, c),
        c != dcid_retried(h, at),
        ev_data(h[at]) == rfc_retry_packet(
            scid,
            c,
            retry_token(cfg.retry_key, (retry_stamp(ev_now(h[at])) + retry_ttl_us()) as u64, ev_peer(h[at - 1]).b@, dcid_retried(h, at)),
            dcid_retried(h, at),
        ),
    ensures
        retry_made(h, cfg, at),
{
}

/// The Retry `h[at]` gives the client the ID `c`.
pub open spec fn retry_gives(h: Seq<Ev>, at: int, c: Seq<u8>, t: Seq<u8>) -> bool {
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    c.len() == 8 && ev_data(h[at]) == rfc_retry_packet(scid, c, t, dcid)
}

/// And no connection of `old` has that ID. `c` is bound: the packet's bytes give it (`lemma_retry_one`).
#[verifier::opaque]
pub open spec fn retry_unheld(h: Seq<Ev>, old: SpecServer, at: int) -> bool {
    exists|c: Seq<u8>, t: Seq<u8>| #[trigger] retry_gives(h, at, c, t) && unissued(old, c)
}

/// Bytes `p`, then `c` with its length byte, then `r`: where `c` is.
proof fn lemma_id_at(p: Seq<u8>, c: Seq<u8>, r: Seq<u8>)
    ensures
        ({
            let x = p + (seq![c.len() as u8] + c) + r;
            let n = p.len() as int;
            x[n] == c.len() as u8 && x.subrange(n + 1, n + 1 + c.len()) == c
        }),
{
    let x = p + (seq![c.len() as u8] + c) + r;
    let n = p.len() as int;
    assert(x.subrange(n + 1, n + 1 + c.len()) =~= c);
}

/// Where a Retry packet has the new connection ID `c`: behind the client's, with its length byte.
#[verifier::spinoff_prover]
proof fn lemma_retry_id(scid: Seq<u8>, c: Seq<u8>, t: Seq<u8>, od: Seq<u8>)
    ensures
        rfc_retry_packet(scid, c, t, od)[6 + scid.len() as int] == c.len() as u8,
        rfc_retry_packet(scid, c, t, od).subrange(7 + scid.len() as int, 7 + scid.len() as int + c.len()) == c,
{
    let h = quic::api_spec::p10a::retry_head(scid, c, t);
    let x = rfc_retry_packet(scid, c, t, od);
    let g = x.skip(h.len() as int);
    let p = seq![0xf0u8, 0x00, 0x00, 0x00, 0x01] + (seq![scid.len() as u8] + scid);
    assert(x =~= h + g);
    assert(x =~= p + (seq![c.len() as u8] + c) + (t + g));
    lemma_id_at(p, c, t + g);
}

/// A Retry packet has one new connection ID.
proof fn lemma_retry_one(scid: Seq<u8>, c: Seq<u8>, t: Seq<u8>, d: Seq<u8>, u: Seq<u8>, od: Seq<u8>)
    requires
        c.len() <= 20 && d.len() <= 20,
        rfc_retry_packet(scid, c, t, od) == rfc_retry_packet(scid, d, u, od),
    ensures
        c == d,
{
    hide(rfc_retry_packet);
    lemma_retry_id(scid, c, t, od);
    lemma_retry_id(scid, d, u, od);
}

/// A Retry's new ID was drawn in the unit that sent it.
#[verifier::spinoff_prover]
proof fn lemma_retry_drawn(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        !(route_spec(old.route, d) is Existing),
        old.hist.len() > 0 && old.hist[0] is Start,
        answered(h, old, d, from, now, at),
        new.hist.len() == at + 1,
        new.hist[at] == h[at],
        retry_sent(old, d, from, now, rnd, new),
    ensures
        drawn_now(h, at, Use::Id, retry_scid(rnd)),
{
    hide(crate::theorem::units_frame);
    assert forall|i: int| old.hist.len() <= i <= at implies !(#[trigger] h[i] is Clock) by {
        assert(i == at - 1 || i == at);
    }
    lemma_retry_drew(old, d, from, now, rnd, h, at);
}

/// Its token gives that ID, and nobody held it.
#[verifier::spinoff_prover]
proof fn lemma_retry_free(h: Seq<Ev>, old: SpecServer, at: int, c: Seq<u8>, t: Seq<u8>)
    requires
        retry_gives(h, at, c, t),
        unissued(old, c),
    ensures
        retry_unheld(h, old, at),
{
    reveal(retry_unheld);
}

/// A Retry.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_retry(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        answered(h, old, d, from, now, at),
        new.hist.len() == at + 1,
        new.hist[at] == h[at],
        shell_route(old, d, from) is NewInitial,
        token_of(old, d, from, now) is NotOurs,
        retry_sent(old, d, from, now, rnd, new),
    ensures
        retry_made(h, cfg, at),
        dcid_retried(h, at) == initial_of(d)->Some_0.0,
        unissued(old, dcid_retried(h, at)),
        retry_unheld(h, old, at),
{
    hide(route_spec);
    hide(unit_turn);
    crate::theorem::lemma_new_initial(old, d, from);
    crate::theorem::lemma_initial_ids(d, old.route);
    lemma_retry_drawn(h, old, d, from, now, rnd, new, at);
    assert(new.hist.last() == h[at]);
    let t = retry_token(old.cfg.retry_key, (retry_stamp(now) + retry_ttl_us()) as u64, from.b@, initial_of(d)->Some_0.0);
    assert(retry_gives(h, at, retry_scid(rnd), t));
    lemma_retry_free(h, old, at, retry_scid(rnd), t);
    assert(new.hist.last() == h[at]);
    assert(quic::route::opens_connection(d, quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat)));
    assert(initial_of(d) is Some);
    assert(token_in(h, cfg, at - 1) is NotOurs);
    lemma_retry_is(h, cfg, at, retry_scid(rnd), initial_of(d)->Some_0.1);
}

/// A refusing close.
#[verifier::spinoff_prover]
proof fn lemma_lift_refusal(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        answered(h, old, d, from, now, at),
        shell_route(old, d, from) is NewInitial,
        ev_data(h[at]) == refusal_of(d, token_of(old, d, from, now) is Stale),
        unissued(old, initial_of(d)->Some_0.0),
        ev_data(h[at]).len() <= d.len(),
    ensures
        close_bytes(h, cfg, at),
        dcid_retried(h, at) == initial_of(d)->Some_0.0,
        unissued(old, dcid_retried(h, at)),
{
    hide(route_spec);
    reveal(close_bytes);
    crate::theorem::lemma_new_initial(old, d, from);
    crate::theorem::lemma_initial_ids(d, old.route);
    assert(token_in(h, cfg, at - 1) == token_of(old, d, from, now));
}

/// Its reason, in the run's words: `close_made`, for no ID that a connection there gave its client.
#[verifier::spinoff_prover]
proof fn lemma_lift_closed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        answered_at(h, cfg, run, units, k, at),
        closed_how(h, cfg, run[k], at),
    ensures
        close_made(h, cfg, ls, at),
        forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], at - 1, dcid_retried(h, at)),
{
    hide(server_ok_run);
    reveal(close_made);
    reveal(closed_how);
    reveal(answered_at);
    lemma_unnamed(h, cfg, run, units, k, ls, dcid_retried(h, at));
    if !(token_in(h, cfg, at - 1) is Stale) {
        assert(unit_turn(run[k], units[k]));
        crate::begun::lemma_no_room(h, cfg, run, units, ls, k);
    }
}

/// A Stateless Reset.
pub proof fn lemma_lift_reset(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        answered(h, old, d, from, now, at),
        rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) == Some(ev_data(h[at])),
    ensures
        reset_answers(h, cfg, at),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let p = choose|p: (int, int)| #[trigger] drew_at(old.hist, u, p);
    lemma_reset_drawn(old.hist, p.0, rnd);
    assert(h.take(at - 1) =~= old.hist);
    assert(old.hist.len() > 1) by {
        assert(clock_read(old.hist));
    }
}

/// Unit `k` answered the datagram before `h[at]` with no connection.
#[verifier::opaque]
pub open spec fn answered_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int) -> bool {
    &&& 0 <= k < units.len() && units[k] is Datagram
    &&& run[k].cfg == cfg
    &&& run[k].hist.is_prefix_of(h)
    &&& run[k].hist.len() == at - 1 && at < h.len()
    &&& h[at - 1] is Recv
}

/// `h[at]` refuses the datagram before it with a close that `old` had a reason for.
#[verifier::opaque]
pub open spec fn closed_how(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, at: int) -> bool {
    close_bytes(h, cfg, at) && unissued(old, dcid_retried(h, at)) && (token_in(h, cfg, at - 1) is Stale || !has_room(old))
}

/// How `h[at]` was sent: by a connection, or as a Version Negotiation packet, or as a Retry or a Stateless Reset to a datagram that named
/// no connection.
#[verifier::opaque]
pub open spec fn sent_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int) -> bool {
    ||| sent_by_life(ls, at)
    ||| versions_told(h, at)
    ||| answered_at(h, cfg, run, units, k, at) && retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at)) && retry_unheld(h, run[k], at)
    ||| answered_at(h, cfg, run, units, k, at) && closed_how(h, cfg, run[k], at)
    ||| answered_at(h, cfg, run, units, k, at) && reset_answers(h, cfg, at) && unissued(run[k], rfc_reset_dcid(ev_data(h[at - 1]))->Some_0)
}

/// A Version Negotiation packet.
proof fn lemma_lift_version(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, at: int)
    requires
        answered(h, old, d, from, now, at),
        shell_route(old, d, from) matches SpecRoute::VersionNegotiation(v) && ev_data(h[at]) == v,
    ensures
        versions_told(h, at),
{
}

/// ... by a datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_answer_how(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        sent_by(old, Unit::Datagram { d, from, now, rnd }, new, at),
        old.hist.len() <= at < new.hist.len(),
        new.hist.is_prefix_of(h),
        old.hist.is_prefix_of(new.hist),
        h[at] is Sent,
    ensures
        answered(h, old, d, from, now, at),
        versions_told(h, at) || retry_made(h, cfg, at) && unissued(old, dcid_retried(h, at)) && retry_unheld(h, old, at) || closed_how(h, cfg, old, at) || reset_answers(h, cfg, at) && unissued(
            old,
            rfc_reset_dcid(d)->Some_0,
        ),
{
    hide(unit_turn);
    assert(new.hist[at] == h[at] && new.hist[at - 1] == h[at - 1]);
    match shell_route(old, d, from) {
        SpecRoute::VersionNegotiation(v) => lemma_lift_version(h, old, d, from, now, at),
        SpecRoute::NewInitial => if crate::taken::refused_by(old, d, from, now, ev_data(h[at])) {
            reveal(crate::taken::refused_by);
            lemma_lift_refusal(h, cfg, old, d, from, now, rnd, at);
            assert(closed_how(h, cfg, old, at)) by {
                reveal(closed_how);
            }
        } else {
            lemma_lift_retry(h, cfg, old, d, from, now, rnd, new, at)
        },
        _ => lemma_lift_reset(h, cfg, old, d, from, now, rnd, at),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sent_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Sent,
    ensures
        sent_how(h, cfg, run, units, ls, k, at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_led_step(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    assert(unit_turn(old, u));
    reveal(sent_how);
    match u {
        Unit::Transmit { .. } => lemma_lift_life(h, cfg, run, units, ls, k, at),
        Unit::Datagram { d, from, now, rnd } => {
            assert(old.hist =~= h.take(old.hist.len() as int));
            assert(old.hist =~= new.hist.take(old.hist.len() as int));
            lemma_answer_how(h, cfg, old, d, from, now, rnd, new, at);
            assert(answered_at(h, cfg, run, units, k, at)) by {
                reveal(answered_at);
            }
        },
        _ => {},
    }
    k
}

/// `sent_for`, of every datagram sent.
#[verifier::spinoff_prover]
proof fn lemma_lift_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        sent_how(h, cfg, run, units, ls, k, at),
        run_ok(h, cfg, run, units),
    ensures
        sent_for(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(sent_how);
    reveal(answered_at);
    if sent_by_life(ls, at) || versions_told(h, at) {
    } else if retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at)) {
        lemma_unnamed(h, cfg, run, units, k, ls, dcid_retried(h, at));
    } else if closed_how(h, cfg, run[k], at) {
        lemma_lift_closed(h, cfg, run, units, ls, k, at);
    } else {
        lemma_unnamed(h, cfg, run, units, k, ls, rfc_reset_dcid(ev_data(h[at - 1]))->Some_0);
        assert(stateless_reset(h, cfg, ls, at));
    }
}

/// `retry_apart`: the ID that the Retry `h[at]` gives names no life.
#[verifier::spinoff_prover]
proof fn lemma_lift_apart_id(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        answered_at(h, cfg, run, units, k, at),
        retry_unheld(h, run[k], at),
    ensures
        retry_apart(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(answered_at);
    reveal(retry_unheld);
    let (c, t) = choose|c: Seq<u8>, t: Seq<u8>| #[trigger] retry_gives(h, at, c, t) && unissued(run[k], c);
    crate::firsts::lemma_first_unnamed(h, cfg, run, units, k, ls, c);
    lemma_unnamed(h, cfg, run, units, k, ls, c);
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    assert forall|d: Seq<u8>, u: Seq<u8>, j: int| #![trigger rfc_retry_packet(scid, d, u, dcid), ls[j]]
        d.len() <= 20 && ev_data(h[at]) == rfc_retry_packet(scid, d, u, dcid) && 0 <= j < ls.len() implies !names(h, cfg, ls[j], at - 1, d) by {
        lemma_retry_one(scid, c, t, d, u, dcid);
    }
}

/// `retry_first` of a Retry.
#[verifier::spinoff_prover]
proof fn lemma_lift_first_retry(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        answered_at(h, cfg, run, units, k, at),
        unissued(run[k], dcid_retried(h, at)),
        retry_unheld(h, run[k], at),
        retry_once(h, ls, at),
    ensures
        retry_first(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(answered_at);
    crate::firsts::lemma_first_unnamed(h, cfg, run, units, k, ls, dcid_retried(h, at));
    lemma_lift_apart_id(h, cfg, run, units, ls, k, at);
}

/// `retry_first`, of every datagram sent.
#[verifier::spinoff_prover]
proof fn lemma_lift_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        sent_how(h, cfg, run, units, ls, k, at),
        !sent_by_life(ls, at) ==> retry_once(h, ls, at),
        run_ok(h, cfg, run, units),
    ensures
        retry_first(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(sent_how);
    reveal(answered_at);
    if sent_by_life(ls, at) || versions_told(h, at) {
    } else if retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at)) && retry_unheld(h, run[k], at) {
        lemma_lift_first_retry(h, cfg, run, units, ls, k, at);
    } else if closed_how(h, cfg, run[k], at) {
        lemma_lift_closed(h, cfg, run, units, ls, k, at);
    } else {
        lemma_unnamed(h, cfg, run, units, k, ls, rfc_reset_dcid(ev_data(h[at - 1]))->Some_0);
        assert(stateless_reset(h, cfg, ls, at));
    }
}

// =====================================================================================================================
// The conjuncts proved
// =====================================================================================================================

/// `life_timed`, from what the run says of the clock reads.
proof fn lemma_lift_timed(h: Seq<Ev>, ls: Seq<Life>, j: int)
    requires
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        ticks_told(h, ls),
    ensures
        life_timed(h, ls[j]),
{
}

/// `numbers_rise`.
proof fn lemma_lift_numbers(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        numbers_rise(h, ls[j]),
        room_kept(h, ls[j]),
{
    hide(server_ok_run);
    crate::numbers::lemma_rise_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    crate::numbers::lemma_numbers_rise(h, ls[j]);
    crate::worn::lemma_worn_upto(h, cfg, run, units, units.len() as int);
    assert(crate::worn::wires_kept(ls[j].acts)) by {
        reveal(crate::worn::spared_at);
    }
    crate::numbers::lemma_room_kept(h, ls[j]);
}

/// `close_last`.
proof fn lemma_lift_close(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        close_last(ls[j]),
{
    hide(server_ok_run);
    crate::shut::lemma_shut_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    crate::shut::lemma_close_last(run[units.len() as int], led_of(run, units, units.len() as int).0, j);
}

/// `credit_kept`, `causes_kept` and `ids_numbered`.
proof fn lemma_lift_credit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        credit_kept(h, cfg, ls[j]),
        causes_kept(h, ls[j]),
        ids_numbered(h, ls[j]),
{
    hide(server_ok_run);
    crate::credit::lemma_within_upto(h, cfg, run, units, units.len() as int);
    crate::causes::lemma_caused_upto(h, cfg, run, units, units.len() as int);
    crate::id_nums::lemma_issued_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    assert(crate::id_nums::in_step(crate::outs::sents(ls[j].acts)));
    crate::id_nums::lemma_life_numbered(h, ls[j]);
}

/// A history starts with `Start`.
pub proof fn lemma_started(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        h.len() > 0 && h[0] is Start,
{
    hide(run_ok);
    lemma_begins(h, cfg, run, units);
}

/// A datagram a `Datagram` unit sent follows the one it took, and no slot changed.
proof fn lemma_answer(old: SpecServer, u: Unit, new: SpecServer, at: int)
    requires
        sent_by(old, u, new, at),
        u is Datagram,
    ensures
        old.hist.len() == at - 1,
        new.slots == old.slots,
        new.hist[at - 1] is Recv,
{
}

/// The histories `x` before a datagram's unit and `y` after it, of `h`.
proof fn lemma_around(h: Seq<Ev>, x: Seq<Ev>, y: Seq<Ev>, at: int)
    requires
        1 <= at < h.len(),
        h[0] is Start,
        x.len() == at - 1,
        x == h.take(at - 1),
        y == h.take(at + 1),
        y[at - 1] is Recv,
    ensures
        at >= 2,
        h[at - 1] is Recv,
        x[0] is Start,
{
}

/// What unit `k` added at `at`, a datagram sent that is no connection's: it answered a datagram.
#[verifier::spinoff_prover]
proof fn lemma_answered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
    ensures
        0 <= k < units.len() == run.len() - 1,
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        sent_by(run[k], units[k], run[k + 1], at),
        units[k] is Datagram,
        run[k + 1].hist.len() == at + 1,
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    if units[k] is Transmit {
        lemma_lift_life(h, cfg, run, units, ls, k, at);
    }
    k
}

/// `h[at]` is no connection's: the unit that sent it, `k`, answered the datagram before it, and made no connection.
pub proof fn lemma_answerer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
    ensures
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.len() == at - 1,
        run[k + 1].hist.len() == at + 1,
        run[k].hist == h.take(at - 1),
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
        run[k + 1].slots == run[k].slots,
        at >= 2 && h[0] is Start && h[at - 1] is Recv,
{
    hide(run_ok);
    let k = lemma_answered(h, cfg, run, units, ls, at);
    lemma_answer(run[k], units[k], run[k + 1], at);
    lemma_started(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    lemma_around(h, run[k].hist, run[k + 1].hist, at);
    k
}

/// The turn before a reset's drew for it and did no other work.
proof fn lemma_reset_turn(h: Seq<Ev>, cfg: SpecConfig, x: Seq<Ev>, at: int, q: int)
    requires
        reset_drew(h, cfg, at, q),
        0 <= at < h.len(),
        x == h.take(at - 1),
    ensures
        turn_draw(x, q) && work_free(x, q),
{
    assert(turn_draw(x, q) && work_free(x, q)) by {
        let pool = choose|pool: Seq<u8>| at > 1 && #[trigger] half_at(h.take(at - 1), q, false, pool);
        assert(half_at(x, q, false, pool));
    }
}

/// `resets_apart`: the unit that made a reset is its turn's one unit of work.
#[verifier::spinoff_prover]
proof fn lemma_lift_reset_draw(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        reset_drew(h, cfg, at, q),
    ensures
        crate::fed_once::unfed(ls, q),
{
    hide(server_ok_run);
    let k = lemma_answerer(h, cfg, run, units, ls, at);
    let x = run[k].hist;
    lemma_reset_turn(h, cfg, x, at, q);
    assert(crate::came::turn_at(x, q)) by {
        assert(q != 1);
    }
    crate::fed_once::lemma_unfed_upto(h, cfg, run, units, q, k, units.len() as int);
    reveal(lives_are);
}

/// `dgrams_sealed`.
proof fn lemma_lift_sealed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        dgrams_sealed(h, cfg, ls[j]),
        crate::spent::dgrams_unspent(h, cfg, ls[j]),
        dgrams_spun(ls[j]),
{
    hide(server_ok_run);
    crate::sealed::lemma_sealed_upto(h, cfg, run, units, units.len() as int);
    reveal(crate::sealed::lives_sealed);
    reveal(lives_are);
    crate::sealed::lemma_went_as(h, cfg, led_of(run, units, units.len() as int).0.ls[j], ls[j]);
    crate::sealed::lemma_went_parts(h, cfg, ls[j]);
}

/// What `accounts_beside` says of each life, but for its datagrams.
pub(crate) proof fn lemma_lift_each(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        life_timed(h, ls[j]) && numbers_rise(h, ls[j]) && credit_kept(h, cfg, ls[j]) && causes_kept(h, ls[j]) && ids_numbered(h, ls[j]),
        close_last(ls[j]) && crate::beside::closes_beside(h, cfg, ls[j], crate::woven::whole(run, units, ls)[j]) && closes_first(h, cfg, ls[j]) && closes_timely(h, cfg, ls[j]) && errors_end(h, cfg, ls[j]) && theirs_last(h, cfg, ls[j]) && resets_last(ls[j]) && reads_heard(h, ls[j]) && replies_owed(h, cfg, ls[j]) && crypto_said(h, cfg, ls[j]) && crypto_given(h, cfg, ls[j]),
        crate::tp_ids::params_plain(cfg) ==> params_told(h, cfg, ls[j]),
        refused_live(h, cfg, ls[j]),
{
    hide(server_ok_run);
    crate::refused_live::lemma_lift_refused(h, cfg, run, units, ls, j);
    lemma_lift_timed(h, ls, j);
    lemma_lift_numbers(h, cfg, run, units, ls, j);
    lemma_lift_credit(h, cfg, run, units, ls, j);
    lemma_lift_close(h, cfg, run, units, ls, j);
    crate::reasons::lemma_lift_reasons(h, cfg, run, units, ls, j);
    crate::timely::lemma_lift_timely(h, cfg, run, units, ls, j);
    crate::ends_on::lemma_lift_ends(h, cfg, run, units, ls, j);
    crate::theirs::lemma_lift_theirs(h, cfg, run, units, ls, j);
    crate::drained::lemma_lift_drained(h, cfg, run, units, ls, j);
    crate::h3_run::lemma_lift_reads(h, cfg, run, units, ls, j);
    crate::owed::lemma_lift_replies(h, cfg, run, units, ls, j);
    crate::spoken::lemma_lift_crypto(h, cfg, run, units, ls, j);
    crate::spoken::lemma_lift_given(h, cfg, ls[j]);
    if crate::tp_ids::params_plain(cfg) {
        crate::sourced::lemma_lift_params(h, cfg, run, units, ls, j);
    }
}

/// The conjuncts of `accounts` that the lives of a run keep.
#[verifier::spinoff_prover]
pub proof fn lemma_accounts_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        ids_own(run.last()),
    ensures
        crate::beside::accounts_beside(h, cfg, ls, crate::woven::whole(run, units, ls)),
{
    hide(server_ok_run);
    lemma_begins(h, cfg, run, units);
    assert forall|j: int| 0 <= j < ls.len() implies life_timed(h, #[trigger] ls[j]) && numbers_rise(h, ls[j]) && credit_kept(h, cfg, ls[j]) && causes_kept(h, ls[j]) && ids_numbered(h, ls[j])
        && close_last(ls[j]) && crate::beside::closes_beside(h, cfg, ls[j], crate::woven::whole(run, units, ls)[j]) && closes_first(h, cfg, ls[j]) && closes_timely(h, cfg, ls[j]) && errors_end(h, cfg, ls[j]) && theirs_last(h, cfg, ls[j]) && resets_last(ls[j]) && reads_heard(h, ls[j])
        && replies_owed(h, cfg, ls[j]) && crypto_said(h, cfg, ls[j]) && crypto_given(h, cfg, ls[j]) && (crate::tp_ids::params_plain(cfg) ==> params_told(h, cfg, ls[j])) by {
        lemma_lift_each(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies refused_live(h, cfg, #[trigger] ls[j]) by {
        lemma_lift_each(h, cfg, run, units, ls, j);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies sent_for(h, cfg, ls, at) && retry_first(h, cfg, ls, at) by {
        let k = lemma_sent_how(h, cfg, run, units, ls, at);
        lemma_lift_sent(h, cfg, run, units, ls, k, at);
        if !sent_by_life(ls, at) {
            crate::once::lemma_lift_once(h, cfg, run, units, ls, at);
        }
        lemma_lift_first(h, cfg, run, units, ls, k, at);
    }
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at) by {
        crate::answers::lemma_lift_answered(h, cfg, run, units, ls, at);
        crate::begun::lemma_lift_begun(h, cfg, run, units, ls, at);
    }
    assert forall|j: int, k: int| 0 <= j < k < ls.len() implies ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]) by {
        crate::firsts::lemma_lift_apart(h, cfg, run, units, ls, j, k);
    }
    assert forall|j: int| 0 <= j < ls.len() implies dgrams_sealed(h, cfg, #[trigger] ls[j]) && crate::spent::dgrams_unspent(h, cfg, ls[j]) && dgrams_spun(ls[j]) by {
        lemma_lift_sealed(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies resets_unreplied(#[trigger] ls[j]) by {
        crate::unreplied::lemma_lift_unreplied(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies tokens_ok(h, cfg, #[trigger] ls[j]) && ids_drawn_for(h, ls[j]) by {
        crate::given::lemma_lift_given(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies goaways_ok(h, #[trigger] ls[j]) by {
        crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies crate::rested::acts_rested(h, #[trigger] ls[j]) by {
        crate::rested::lemma_lift_rested(h, cfg, run, units, ls, j);
    }
    crate::client_reset::lemma_lift_resets(h, cfg, run, units, ls);
    crate::stays::lemma_lift_home(h, cfg, run, units, ls);
    assert forall|j: int| 0 <= j < ls.len() implies room_kept(h, #[trigger] ls[j]) by {
        lemma_lift_numbers(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies amp_kept(h, cfg, #[trigger] ls[j]) && echoes_kept(h, ls[j]) && closes_kept(h, ls[j]) by {
        crate::attributed::lemma_lift_amp(h, cfg, run, units, ls, j);
    }
    assert forall|j: int| 0 <= j < ls.len() implies gone_known(h, cfg, #[trigger] ls[j]) by {
        crate::gone_told::lemma_lift_gone(h, cfg, run, units, ls, j);
    }
    assert(resets_apart(h, cfg, ls)) by {
        assert forall|at: int, q: int, j: int, i: int| #![trigger reset_drew(h, cfg, at, q), ls[j].acts[i]]
            0 <= at < h.len() && h[at] is Sent && !sent_by_life(ls, at) && reset_drew(h, cfg, at, q) && 0 <= j < ls.len() && 0 <= i
                < ls[j].acts.len() implies (ls[j].acts[i] matches Act::Tls { rand, .. } ==> rand != q) by {
            lemma_lift_reset_draw(h, cfg, run, units, ls, at, q);
        }
    }
    assert(draws_apart(ls)) by {
        crate::fed_once::lemma_fed_upto(h, cfg, run, units, units.len() as int);
        reveal(crate::fed_once::fed_apart);
        reveal(lives_are);
        assert forall|j: int, k: int| 0 <= j < k < ls.len() implies rand_apart(#[trigger] ls[j], #[trigger] ls[k]) by {
            assert forall|m: u64, n: u64| #[trigger] ls[j].ids.contains_key(m) && #[trigger] ls[k].ids.contains_key(n) implies ls[j].ids[m]
                != ls[k].ids[n] by {
                assert(ls[j].ids.dom().contains(m) && ls[k].ids.dom().contains(n));
            }
        }
    }
}

/// The history of a run begins with its start.
proof fn lemma_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        begins_with(h, cfg),
{
    crate::taken::lemma_prefix(h, cfg, run, units, 0);
    assert(run[0].hist[0] == h.take(run[0].hist.len() as int)[0]);
}

} // verus!
