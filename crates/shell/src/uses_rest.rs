//! What was received, at every clock read and not only at a wait (`moves::lives_asleep`): an open connection that is not in the backlog
//! owes no `Tls`, `Read`, `Fin` or `Reply` duty, and one in the backlog has such a duty in hand (`lemma_lives_asleep`). So the premise
//! left of `lives_asleep` (`lives_asleep_rest`) says of those four only what a connection that is no longer open owes, that shows no end and is over
//! for one of the reasons of `shut_silent::unshown`: for any other it is ending or lapsed by its acts, and owes none (`lemma_silent_owes_none`).
//! An open connection owes no `Control` duty at any clock read either, nor, once the handshake is complete, CRYPTO data or a probe of the
//! handshake's packets (`settled_duty`, from `resting::lemma_control_at`). One not in the backlog whose client has not moved owes no
//! credit to send (`rest_credit`). An open connection owes no `Close` at any clock read: nothing it took in must end it (`uses_close`).
//! Before that, from the client's first Handshake packet on, `uses_hs` has the same of a client that had not moved (`hs_settled`).
//! The connection not in the backlog has no work left (`units::units_inv`): TLS and HTTP/3 have all that came (`used`), no request waits
//! for its answer (`requests`), and a response owed and not written is one for which the master asks none (`not_cut`) or waits behind
//! another (`held_back`).
#![allow(unused_imports)]
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use vstd::prelude::*;
use quic::api_spec::conn_paths::v_due;

use crate::blind::lemma_blind_owed;
use crate::dropped::slot_sound;
use crate::exact::*;
use crate::master::*;
use crate::moves::*;
use crate::moves::rests;
use crate::no_reply_lost::{cut_off, lemma_reply_kept, reply_kept};
use crate::owed::*;
use crate::h3_run::*;
use crate::replies::lemma_held_on;
use crate::requests::{lemma_none_owed, none_owed};
use crate::shut_owes::{closed_in, end_shown};
use crate::uses_ended::spoke_and_ended;
use crate::uses_took::took_and_ended;
use crate::uses_tls::tls_shut;
use crate::uses_drain::{answered_at_once, shut_by_packet, shut_for_good};
use crate::uses_wake::closed_first;
use crate::uses_held::{close_held, lemma_held_owes_none, lemma_space_owes_none, space_out};
use crate::shut_silent::unshown;
#[cfg(verus_keep_ghost)]
use crate::gone_free::free_held;
#[cfg(verus_keep_ghost)]
use crate::gone_left::left_held;
use crate::soon::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::units::work_due;
use crate::fair::view_sound;
use crate::used::*;
use crate::uses_hs::{hs_settled, lemma_hs_done};
use crate::cut_run::{cut, lemma_cut, lemma_cut_lives};
use crate::home_begun::{begun_as, control_begun, lemma_begun_at, lemma_crypto_free};
use crate::home_rtt::{stayed, tps_as};
use crate::resting::{lemma_control_at, lemma_run_len, lemma_tps_back, wrote_last};
use crate::rest_credit::{credit_quiet, lemma_credit_done};
use crate::slept::lemma_whole_tick;
use crate::woven::{lemma_wholes_upto, whole, whole_of, wholes};
use crate::lives::{led, ticks_ok};
use crate::outs::lives_told;
use crate::blind_rest::lemma_strip_reads;
use tls::flight::Level;
use crate::units::slot_due;
use crate::wake::timer_of;
use quic::route::ConnId;
use quictls::resets::quiet;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::rested::{lemma_all_used, pumped};

verus! {

/// What the flushed output of a clock read settles already, of an open connection: HTTP/3's control stream is written, and once the
/// handshake is complete no CRYPTO data and no probe of the handshake's packets is owed; and of one whose client has not moved, no
/// credit for data, and if it is not in the backlog (`queued`) none for streams to open (`rest_credit`).
pub open spec fn settled_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, queued: bool, d: Duty) -> bool {
    ||| d is Control
    ||| until_tick(l, n) matches Some(a) && past_handshake(h.take(n), cfg, l, a, d)
    ||| (d is Streams ==> !queued) && credit_quiet(h, cfg, l, n, d)
}

/// What the server's flushed output settles of an open connection that is not in the backlog, at any clock read, if its client had not moved
/// by then: every duty that is proved at a wait (`master::lifted`), but that what waits for time may be owed where its timer is due
/// (`lemma_unqueued_rested`).
pub open spec fn rested_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, d: Duty) -> bool {
    until_tick(l, n) matches Some(a) && lifted(h.take(n), cfg, l, a, d) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)
}

/// The part of it that rests on the output alone (`resting::sent_duty`), which a queued connection owes no more than one that is not: the
/// probes, the challenges, and what waits for time (`lemma_queued_sent`). The second challenge, of 1200 bytes, follows an answer, and a client
/// that stayed sent none (`lemma_no_wide`).
pub open spec fn queued_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, d: Duty) -> bool {
    until_tick(l, n) matches Some(a) && (d is Challenge || crate::resting::sent_duty(h.take(n), cfg, l, a, d)) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)
}

/// ... and the part that rests on recovery's queue being empty too (`resting::again_duty`): what was sent once, and that every packet decided
/// is counted. It is empty at every clock read (`settled::clocked_ok`).
pub open spec fn again_owed(v: SpecServer, c: ConnId, h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, d: Duty) -> bool {
    &&& until_tick(l, n) matches Some(a) && crate::resting::again_duty(h.take(n), cfg, l, a, d) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)
}

/// A new connection ID where the connection holds all it wants of them: owed by no connection that has none waiting to be sent,
/// wherever its client went (`lemma_new_moved`), and by none whose client had not moved, queued or not (`lemma_full`). One whose
/// client moved and that has one waiting: no tie says that where the acts find room the server's connection did too.
pub open spec fn full_duty(v: SpecServer, c: ConnId, h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, d: Duty) -> bool {
    &&& d is NewId && !quic::api_spec::conn_paths::v_wants_id(v.slots[c].q.h3s.conn)
    &&& v.slots[c].q.h3s.conn.cids.local_cids.pending_spec().len() == 0 || (until_tick(l, n) matches Some(a) && exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
}

/// A new connection ID of a connection short of one whose redraw is not due. While every timer's part of its draw was fresh
/// (`redue::fresh_timers`) it has its ground (`redue::marked`): a draw since it was last heard from was repeated.
#[verifier::opaque]
pub open spec fn short_duty(t: Told, c: ConnId, k: int, d: Duty) -> bool {
    let q = t.r.views[k].slots[c].q;
    d is NewId && crate::redue::short(q) && !v_due(q.h3s.conn) && crate::redue::fresh_timers(t.run, t.units, t.at[k])
}

/// Life `l` is ending, lapsed, or without a path, by its acts until the clock read `h[n]`.
pub open spec fn done_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && (ending(h.take(n), cfg, l, a) || lapsed(h.take(n), cfg, l, a) || no_path(h.take(n), cfg, l, a))
}

/// What is left of `lives_asleep`: at every clock read, what is sent, `Control`, and what waits for time is owed only where the server has
/// it in hand (`keeps`: a due timer), but for `Close` (`uses_close`), `settled_duty`, `uses_hs::hs_settled` and `queued_duty`, `again_owed`, `full_duty` and `short_duty` of an open connection and `rested_duty`
/// of one that is not queued either; no `Close` of a connection the client closed
/// or reset (`gone::peer_end`, or draining, `shut_owes`), nor in a space where it logged one (`shut_owes::closed_in`), nor of a closing connection with no close whose client
/// stayed at one address (`uses_held::close_held`: the amplification limit holds it back, or the state is not met), nor in a space the
/// handshake has no close for (`uses_held::space_out`), nor any `Close` once one was sent;
/// nor of a Closed one whose client stayed at one address and that nothing had ended by its last datagram (`uses_ended`),
/// or that the last packet heard ended by itself (`uses_took`),
/// or that TLS ended with no CONNECTION_CLOSE of ours sent (`uses_tls`);
/// and a connection that is no longer open, shows none of its end (`shut_owes::end_shown`) and is over for a
/// reason that its acts do not make an end of (`shut_silent::unshown`) owes nothing of what it received. Of one that is no longer open and
/// shows its end, is ending, lapsed or without a path by its acts (`done_for`), is not `unshown`, or holds its close back for a reason that the
/// server must or may close for (`gone_free::free_held`, `gone_left::left_held` once the slot has left Closing), only `Wake` and `Close` are asked for.
/// Nor is `Wake` of a Closed one asked: its teardown is work, so it is on the backlog ring (`lemma_closed_queued`); nor of a Closing or
/// Draining one that we closed before anything else ended it (`uses_wake::closed_first`): the period ends by the time the client may see it;
/// nor of a Closing one, or a Draining one that counts no close, whose client closed or broke it while we had sent none (`uses_drain::shut_by_packet`),
/// nor of one where our close for that packet went before the clock was read again (`uses_drain::answered_at_once`);
/// nor of one whose close is none the server was free not to send, if such a packet ended it, whenever our close went
/// (`uses_drain::shut_for_good`: only a close by choice restarts the period; also where only a later `Read` with no clock read
/// between shows the end).
#[verifier::opaque]
pub open spec fn lives_asleep_rest(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) ==> {
        let (v, l) = (t.r.views[k], ls[j]);
        let n = v.hist.len() as int;
        &&& forall|d: Duty| !uses(d) && !(v.slots[c].q.h3s.conn.v_phase_spec() is Open && (d is Close || settled_duty(h, cfg, l, n, v.backlog.contains(c), d) || hs_settled(
            h, cfg, l, n, v.slots[c].q, d) || queued_duty(h, cfg, l, n, d) || again_owed(v, c, h, cfg, l, n, d) || full_duty(v, c, h, cfg, l, n, d) || short_duty(t, c, k, d) || !v.backlog.contains(c) && rested_duty(h, cfg, l, n, d))) && !(d is Close && (crate::gone::peer_end(v.slots[c].q.h3s.conn) || v.slots[c].q.h3s.conn.v_phase_spec() is Draining || closed_in(v.slots[c].q.h3s.conn, d->Close_0))) && !(d is Close && (close_held(v.slots[c].q, h, cfg, l, n) || space_out(v.slots[c].q, d->Close_0))) && !(d is Close && quic::api_spec::held::has_close(v.slots[c].q.h3s.conn.out_log)) && !(d is Close && v.slots[c].q.h3s.conn.v_phase_spec() is Closed && (spoke_and_ended(h, cfg, l, n) || took_and_ended(h, cfg, l, n) || tls_shut(h, cfg, l, n))) && !(d is Wake && v.slots[c].q.h3s.conn.v_phase_spec() is Closed) && !(d is Wake && (v.slots[c].q.h3s.conn.v_phase_spec() is Closing || v.slots[c].q.h3s.conn.v_phase_spec() is Draining) && closed_first(h, cfg, l, n)) && !(d is Wake && (v.slots[c].q.h3s.conn.v_phase_spec() is Closing || v.slots[c].q.h3s.conn.v_phase_spec() is Draining && v.slots[c].q.h3s.conn.v_closes() == 0) && shut_by_packet(h, cfg, l, n)) && !(d is Wake && (v.slots[c].q.h3s.conn.v_phase_spec() is Closing || v.slots[c].q.h3s.conn.v_phase_spec() is Draining) && answered_at_once(h, cfg, l, n)) && !(d is Wake && (v.slots[c].q.h3s.conn.v_phase_spec() is Closing || v.slots[c].q.h3s.conn.v_phase_spec() is Draining) && !v.slots[c].q.h3s.conn.lc.lc.choice_spec() && shut_for_good(h, cfg, l, n)) && !(!(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !(d is Wake || d is Close) && (end_shown(v.slots[c].q.h3s.conn) || !unshown(h, cfg, l, until_tick(l, n)->0, n) || done_for(h, cfg, l, n) || free_held(v.slots[c].q, h, cfg, l, n) || left_held(v.slots[c].q, h, cfg, l, n))) && #[trigger] owing(h, cfg, l, n, timer_of(v, c), d) ==> keeps(v, c, d)
        &&& !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) && unshown(h, cfg, l, until_tick(l, n)->0, n)
            && !free_held(v.slots[c].q, h, cfg, l, n) && !left_held(v.slots[c].q, h, cfg, l, n)
            ==> forall|d: Duty| uses(d) ==> !#[trigger] owing(h, cfg, l, n, timer_of(v, c), d)
    }
}

/// A connection with no work left and nothing wrong with it is idle (`used::idle`).
pub proof fn lemma_no_work(q: SpecQuicServer)
    requires
        slot_sound(q),
        pumped(q.h3s),
        quictls::api_spec::tls_broke::unbroken(q),
        !work_due(q),
    ensures
        idle(q),
{
    assert(!q.v_has_backlog_spec()) by { reveal(work_due) }
    reveal(idle);
}

/// An idle open connection, its life `l` and the acts `a` that differ from the life's in loss recovery's alone owe nothing of what came.
#[verifier::spinoff_prover]
proof fn lemma_idle_takes(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, m: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        known(h, cfg, l, q),
        idle(q),
        q.h3s.conn.v_phase_spec() is Open,
        strip(a) == strip(l.acts),
        starts(a) && starts(l.acts),
        d is Tls || d is Read || d is Fin,
    ensures
        !owes(h, cfg, m, a, until, d),
{
    lemma_idle_used(h, cfg, l, q);
    lemma_taken_same(h, a, l.acts);
    match d {
        Duty::Tls(lv, n) => lemma_no_tls_due(h, cfg, m, a, until, lv, n),
        Duty::Read(id, n) => lemma_no_read_due(h, cfg, m, a, until, id, n),
        Duty::Fin(id) => lemma_no_fin_due(h, cfg, m, a, until, id),
        _ => {},
    }
}

/// What is said of the acts of what came is said of acts that differ from them in loss recovery's alone.
#[verifier::spinoff_prover]
proof fn lemma_taken_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        all_taken(h, b),
        strip(a) == strip(b),
        starts(a) && starts(b),
    ensures
        all_taken(h, a),
{
    reveal(all_taken);
    lemma_unread_same(h, a, b, 0);
    let g = frames_in(h, a);
    assert forall|lv: Level| #[trigger] tls_fed(a, lv) >= in_order_of(crypto_chunks(g, kind_at(lv))).len() by {
        lemma_strip_reads(a, 0, lv);
        lemma_strip_reads(b, 0, lv);
        assert(tls_fed(b, lv) >= in_order_of(crypto_chunks(g, kind_at(lv))).len());
    }
    assert forall|id: u64| id % 2 == 0 && !(#[trigger] h3_read(a, id)).1 implies dropped(g, id) || h3_read(a, id).0 >= bytes_in(g, id).len() && !ended_at(
        g, id, h3_read(a, id).0) by {
        lemma_unread_same(h, a, b, id);
        assert(h3_read(b, id) == h3_read(a, id));
    }
}

/// An open connection that is not in the backlog owes no `Reply` duty.
#[verifier::spinoff_prover]
proof fn lemma_reply_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !t.r.views[k].backlog.contains(c),
    ensures
        !owes(
            h.take(pos(t.r, k)),
            cfg,
            ms[j],
            until_tick(ms[j], pos(t.r, k))->0,
            timer_of(t.r.views[k], c),
            Duty::Reply(id),
        ),
{
    let n = pos(t.r, k);
    let v = t.r.views[k];
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    let (q, l) = (v.slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j]);
    let (g, a) = (h.take(n), until_tick(ms[j], n)->0);
    let d = Duty::Reply(id);
    if owes(g, cfg, ms[j], a, timer_of(v, c), d) {
        lemma_debt_until(g, cfg, ms[j], a, timer_of(v, c), Some(ev_now(h[n])), d);
        assert(debt(g, cfg, ms[j], a, Some(ev_now(h[n])), d));
        lemma_owes_answer(g, cfg, ms[j], a, Some(ev_now(h[n])), id);
        lemma_unread_same(g, a, l.acts, id);
        lemma_blind_owed(g, cfg, ms[j], ms[j], a, l.acts, id);
        assert(none_owed(q)) by {
            assert(quic::h3_server_api::h3s_held_ok(q.h3s)) by {
                reveal(known);
                reveal(held);
            }
            lemma_none_owed(q);
        }
        lemma_reply_kept(g, cfg, l, q, id);
        assert(reply_kept(g, cfg, l, q, id));
        if answered(g, cfg, l, l.acts, id) {
            lemma_held_on(t, h, cfg, ls, ms, j, c, k);
            lemma_answer_kept(g, cfg, l, ms[j], l.acts, a, id);
        } else if cut_off(q, id) {
            crate::not_cut::lemma_cut_excused(t, h, cfg, ls, ms, j, c, k, id);
        } else {
            crate::held_back::lemma_ahead_clogs(t, h, cfg, ls, ms, j, c, k, id);
        }
    }
}

/// What the debt of a response says of an answer.
proof fn lemma_owes_answer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        debt(h, cfg, l, a, until, Duty::Reply(id)),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        id % 4 == 0,
        !answered(h, cfg, l, a, id),
{
}

/// A response that the shorter life had written is written by the longer one, with its acts or with loss recovery's among them.
#[verifier::spinoff_prover]
proof fn lemma_answer_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        answered(h, cfg, l, a, id),
        id % 4 == 0,
        l.out.contains_key(id) ==> m.out.contains_key(id) && m.out[id] == l.out[id],
        strip(a) == strip(b),
        starts(a) && starts(b),
    ensures
        answered(h, cfg, m, b, id),
{
    lemma_unread_same(h, a, b, id);
    assert(answered(h, cfg, m, a, id));
    lemma_blind_owed(h, cfg, m, m, a, b, id);
}

/// **A connection that is open and not in the backlog owes nothing of what it received**, at any clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_unqueued_used(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !t.r.views[k].backlog.contains(c),
        uses(d),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    let n = pos(t.r, k);
    let v = t.r.views[k];
    reveal(owing);
    if d is Reply {
        lemma_reply_done(t, h, cfg, ls, ms, j, c, k, d->Reply_0);
    } else {
        lemma_view_at(t, h, cfg, ls, ms, j, c, k);
        let (q, l) = (v.slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j]);
        lemma_no_work(q);
        lemma_idle_takes(h.take(n), cfg, l, q, ms[j], until_tick(ms[j], n)->0, timer_of(v, c), d);
    }
}

/// The whole life's acts before the clock read right after view `k` of the run are those it had at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_acts_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        life_timed(h, ms[j]),
        clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
    ensures
        until_tick(ms[j], run[k].hist.len() as int) == Some(whole_of(run, units, k)[j]),
{
    hide(server_ok_run);
    let (n, len) = (run[k].hist.len() as int, units.len() as int);
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    let w = led_of(run, units, k).0;
    assert(led(w, j));
    lemma_whole_tick(h, cfg, run, units, k, j, n);
    lemma_wholes_upto(h, cfg, run, units, k + 1, len);
    let (f, g) = (whole_of(run, units, k)[j], whole_of(run, units, len)[j]);
    crate::waited_lives::lemma_life_kept(h, cfg, run, units, k, k + 1, j);
    assert(j < whole_of(run, units, k + 1).len()) by {
        lemma_wholes_upto(h, cfg, run, units, k + 1, k + 1);
        reveal(wholes);
    }
    assert(whole_of(run, units, k + 1)[j].is_prefix_of(g));
    assert(ms[j].acts == g);
    assert(g[f.len() as int] == (Act::Tick { at: n })) by {
        assert(g.take(f.len() as int + 1)[f.len() as int] == g[f.len() as int]);
    }
    assert(g.take(f.len() as int) =~= f) by {
        assert forall|i: int| 0 <= i < f.len() implies g[i] == f[i] by {
            assert(g.take(f.len() as int + 1)[i] == g[i]);
        }
    }
    let l = ms[j];
    let e = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: n });
    assert(l.acts[f.len() as int] == (Act::Tick { at: n }));
    assert(0 <= e < l.acts.len() && l.acts[e] == (Act::Tick { at: n }));
    assert(e == f.len());
}

/// An open connection owes none of `settled_duty` at a clock read, queued or not.
#[verifier::spinoff_prover]
proof fn lemma_settled_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        settled_duty(h, cfg, ms[j], pos(t.r, k), t.r.views[k].backlog.contains(c), d),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    hide(server_ok_run);
    if d is Data || d is StreamData || d is Streams {
        lemma_credit_done(t, h, cfg, ls, ms, j, c, k, d);
        return;
    }
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units, len) = (t.run, t.units, t.units.len() as int);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && ticks_all(h, ls) && life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(clock_next(run, units, i) && n < h.len() && h[n] is Clock) by {
        assert(over_all(t.r, h) && woven_at_ok(t)) by {
            reveal(told_ok);
        }
        assert(t.r.views.len() == t.r.ts.len() + 1) by {
            reveal(over_all);
        }
        lemma_step_in(t.r, h, k);
        lemma_clock_unit(t, h, cfg, k);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    assert(led_of(run, units, len).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, len).0, ms));
    assert(begun_as(led_of(run, units, len).0, ms)) by {
        assert forall|i: int| 0 <= i < ls.len() && (#[trigger] ls[i]).out.contains_key(3) implies control_begun(ms[i]) by {
            assert(crate::wrote::out_formed(ls[i]));
            assert(ms[i].out == ls[i].out);
        }
    }
    lemma_tps_back(h, cfg, run, units, ms, i, len);
    lemma_begun_at(h, cfg, run, units, ms, i, len);
    lemma_run_len(h, cfg, run, units);
    lemma_cut(h, cfg, run, units, i);
    lemma_cut_lives(run, units, i, i);
    let (r2, u2) = cut(run, units, i);
    let g = run[i].hist;
    assert(g == h.take(n));
    lemma_control_at(g, cfg, r2, u2, ms, i, c);
    let l = ms[j];
    let until = timer_of(v, c);
    reveal(owing);
    if hs_complete(g, cfg, l, a) {
        if d is Control {
            lemma_control_none(g, cfg, l, a, until);
        } else {
            lemma_crypto_free(g, cfg, l, a, until, d);
        }
    } else if d is Control {
        lemma_control_none(g, cfg, l, a, until);
    }
}

proof fn lemma_control_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a) ==> control_begun(l),
    ensures
        !debt(h, cfg, l, a, until, Duty::Control),
{
}

/// The clock read that step `i` of the run took found every connection flushed.
proof fn lemma_clocked_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        clock_next(run, units, i),
    ensures
        0 <= i < units.len() && units[i] is Observe,
        exists|slept: Option<Option<u64>>| #[trigger] crate::settled::clocked_ok(run[i], slept),
{
    assert(unit_ok(run[i], units[i], run[i + 1]));
    let slept = match units[i] {
        Unit::Observe { e: Ev::Clock { slept, .. } } => slept,
        _ => None,
    };
    assert(crate::settled::clocked_ok(run[i], slept));
}

/// At view `i` of the run, of a life `j` that a slot leads: its client had stayed, if by its acts until then it had not moved.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_stayed_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        same_lives(ls, ms),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        0 <= i <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, i).0.ls.len(),
        stayed_till(h, ms[j], whole_of(run, units, i)[j], run[i].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, i).0, j, x),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|i2: int| 0 <= i2 < ls.len() implies ticks_ok(h, #[trigger] ls[i2]) by {
        reveal(ticks_all);
    }
    crate::home_end::lemma_stays_till(h, cfg, run, units, ls, j);
    reveal(crate::resting::stays_till_all);
}

/// What the lives of the view are, as `resting::lemma_rested_told` asks it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= i <= units.len(),
    ensures
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i).0, ms),
        begun_as(led_of(run, units, i).0, ms),
        crate::home_sent::outs_as(led_of(run, units, i).0, ms),
{
    let len = units.len() as int;
    assert(led_of(run, units, len).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, len).0, ms));
    assert(begun_as(led_of(run, units, len).0, ms)) by {
        assert forall|i2: int| 0 <= i2 < ls.len() && (#[trigger] ls[i2]).out.contains_key(3) implies control_begun(ms[i2]) by {
            assert(crate::wrote::out_formed(ls[i2]));
            assert(ms[i2].out == ls[i2].out);
        }
    }
    assert(crate::home_sent::outs_as(led_of(run, units, len).0, ms));
    assert(tps_as(led_of(run, units, len).0, ls));
    lemma_tps_back(h, cfg, run, units, ms, i, len);
    lemma_tps_back(h, cfg, run, units, ls, i, len);
    lemma_begun_at(h, cfg, run, units, ms, i, len);
    crate::home_sent::lemma_outs_at(h, cfg, run, units, ms, i, len);
}

/// `d` is one of `lifted`, and owed.
#[verifier::opaque]
spec fn owed_lifted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    lifted(h, cfg, l, a, d) && owes(h, cfg, l, a, until, d)
}

/// `rested_duty` at view `i`, of a slot with no work left, by the acts its life had then.
#[verifier::spinoff_prover]
proof fn lemma_rested_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        clock_next(run, units, i),
        run[i].hist.len() < h.len() && h[run[i].hist.len() as int] is Clock,
        leads(run, units, i, c, j),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !crate::units::work_due(run[i].slots[c].q),
        stayed(h, led_of(run, units, i).0, j, x),
        owed_lifted(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), d),
    ensures
        d is Wake && slot_due(run[i], c, run[i].last_now),
{
    lemma_slot_read(h, cfg, run, units, ls, i, c, j);
    lemma_told_here(h, cfg, run, units, ls, ms, j, c, i, x, d);
}

/// The slot of a life that is led at a clock read, with no work left: flushed, and waited for unless its time has come.
#[verifier::spinoff_prover]
proof fn lemma_slot_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        clock_next(run, units, i),
        run[i].hist.len() < h.len() && h[run[i].hist.len() as int] is Clock,
        leads(run, units, i, c, j),
        !crate::units::work_due(run[i].slots[c].q),
    ensures
        0 <= i < units.len() && units[i] is Observe,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_flushed(run[i], c),
        !slot_due(run[i], c, run[i].last_now) ==> crate::settled::slot_waited(run[i], c, timer_of(run[i], c)),
{
    lemma_clocked_unit(h, cfg, run, units, i);
    let slept = choose|slept: Option<Option<u64>>| #[trigger] crate::settled::clocked_ok(run[i], slept);
    assert(run[i].slots.contains_key(c) && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j) by {
        crate::turn_lives::lemma_slot_ticks(h, cfg, run, units, ls, i, c);
    }
    crate::settled::lemma_clocked_slot(run[i], slept, c);
}

#[verifier::spinoff_prover]
proof fn lemma_told_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, ms),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len() && units[i] is Observe,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_flushed(run[i], c),
        !slot_due(run[i], c, run[i].last_now) ==> crate::settled::slot_waited(run[i], c, timer_of(run[i], c)),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, j, x),
        owed_lifted(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), d),
    ensures
        d is Wake && slot_due(run[i], c, run[i].last_now),
{
    let (v, until) = (run[i], timer_of(run[i], c));
    lemma_rested_view(h, cfg, run, units, ls, ms, j, c, i, x, until);
    // the contract's own names (`lemma_rested_view`)
    let j2 = led_of(run, units, i).0.who[c];
    let (g, l, a) = (run[i].hist, ms[j2], whole_of(run, units, i)[j2]);
    assert(owed_lifted(g, cfg, l, a, until, d));
    assert(lifted(g, cfg, l, a, d) && owes(g, cfg, l, a, until, d)) by {
        reveal(owed_lifted);
    }
    assert(d is Wake);
    if !slot_due(v, c, v.last_now) {
        assert(rested_ok(g, cfg, l, a, until));
        reveal(rested_ok);
    }
}

/// The whole life wrote what its life wrote.
#[verifier::spinoff_prover]
proof fn lemma_wrote_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        tps_as(led_of(run, units, i).0, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        wrote_last(run, units, ms[j], j),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        assert(w.who.dom().contains(c));
    }
    assert(ls[j] == led_of(run, units, units.len() as int).0.ls[j]) by {
        reveal(lives_are);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    crate::resting::lemma_wrote_last(run, units, ls[j], ms[j], j);
}

/// `resting::lemma_rested_told`, of the whole lives of the server.
#[verifier::spinoff_prover]
proof fn lemma_rested_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, ms),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len() && units[i] is Observe,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_flushed(run[i], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        ({
            let j2 = led_of(run, units, i).0.who[c];
            let (g, l, a) = (run[i].hist, ms[j2], whole_of(run, units, i)[j2]);
            &&& crate::settled::slot_waited(run[i], c, until) ==> rested_ok(g, cfg, l, a, until)
            &&& forall|d: Duty| lifted(g, cfg, l, a, d) && !(d is Wake) ==> !#[trigger] owes(g, cfg, l, a, until, d)
        }),
{
    hide(server_ok_run);
    hide(lives_told);
    lemma_view_lives(h, cfg, run, units, ls, ms, i);
    assert(wrote_last(run, units, ms[j], j)) by {
        lemma_wrote_of(h, cfg, run, units, ls, ms, j, c, i);
    }
    crate::resting::lemma_rested_told(h, cfg, run, units, ls, ms, i, c, x, until);
}

/// The step of the run that the clock read of view `k` of the schedule is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_read_step(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
    ensures
        server_ok_run(h, cfg, t.run, t.units),
        lives_are(t.run, t.units, ls),
        ticks_all(h, ls),
        same_lives(ls, ms),
        clock_next(t.run, t.units, t.at[k]),
        pos(t.r, k) < h.len() && h[pos(t.r, k)] is Clock,
{
    assert(server_ok_run(h, cfg, t.run, t.units) && lives_are(t.run, t.units, ls) && ticks_all(h, ls) && same_lives(ls, ms)) by {
        reveal(told_ok);
    }
    assert(over_all(t.r, h) && woven_at_ok(t)) by {
        reveal(told_ok);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    lemma_step_in(t.r, h, k);
    lemma_clock_unit(t, h, cfg, k);
}

/// An open connection that is not in the backlog, of a client that had not moved, owes none of `rested_duty` at a clock read, but what
/// waits for time where its timer is due.
#[verifier::spinoff_prover]
proof fn lemma_unqueued_rested(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        accounts_woven(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !t.r.views[k].backlog.contains(c),
        rested_duty(h, cfg, ms[j], pos(t.r, k), d),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        keeps(t.r.views[k], c, d),
{
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units) = (t.run, t.units);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(life_timed(h, ls[j]) && ms.len() == ls.len()) by {
        reveal(accounts_woven);
        reveal(same_lives);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    assert(run[i] == v && run[i].hist == h.take(n));
    lemma_led_longer(h, cfg, run, units, i, j);
    lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    assert(owed_lifted(h.take(n), cfg, ms[j], a, timer_of(v, c), d)) by {
        reveal(owing);
        reveal(owed_lifted);
    }
    lemma_rested_here(h, cfg, run, units, ls, ms, j, c, i, x, d);
}

/// An open connection short of an ID owes at a clock read none but what `may_leave` allows: by the ground its redraw has.
#[verifier::spinoff_prover]
proof fn lemma_short(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        short_duty(t, c, k, d),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        may_leave(h.take(pos(t.r, k)), ms, until_tick(ms[j], pos(t.r, k))->0, d),
{
    hide(server_ok_run);
    reveal(short_duty);
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    let a = until_tick(ms[j], n)->0;
    assert(server_ok_run(h, cfg, t.run, t.units) && lives_are(t.run, t.units, ls) && same_lives(ls, ms)) by {
        reveal(told_ok);
    }
    assert(run_ok(h, cfg, t.run, t.units)) by {
        reveal(server_ok_run);
    }
    assert(crate::redue::grounded(t.run, t.units, i, c)) by {
        assert(crate::redue::marked(t.run, t.units, i)) by {
            assert(woven_at_ok(t) && over_all(t.r, h)) by {
                reveal(told_ok);
            }
            assert(t.r.views.len() == t.r.ts.len() + 1) by {
                reveal(over_all);
            }
            assert(0 <= k < t.r.views.len()) by {
                reveal(reads_at);
            }
            reveal(woven_at_ok);
        }
        reveal(crate::redue::marked);
        assert(t.run[i].slots.contains_key(c));
        assert(t.run[i] == v) by {
            assert(woven_at_ok(t)) by {
                reveal(told_ok);
            }
            reveal(woven_at_ok);
        }
    }
    assert(owed_new(h.take(n), cfg, ms[j], a, timer_of(v, c), d)) by {
        reveal(owing);
        reveal(owed_new);
    }
    let x = choose|x: int| #[trigger] crate::redue::unheard_since(t.run, t.units, x, i, c);
    crate::new_ids::lemma_unheard_told(h, cfg, t.run, t.units, x, i, c, a);
    if crate::master::id_draw_repeated(h.take(n), cfg, a) {
        lemma_new_unexcused(h.take(n), cfg, ms[j], a, timer_of(v, c), d);
    }
}

/// A new connection ID owed.
#[verifier::opaque]
spec fn owed_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    d is NewId && owes(h, cfg, l, a, until, d)
}

proof fn lemma_new_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        owed_new(h, cfg, l, a, until, d),
    ensures
        hs_complete(h, cfg, l, a) && owes_id(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a),
{
    reveal(owed_new);
}

proof fn lemma_new_unexcused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        owed_new(h, cfg, l, a, until, d),
    ensures
        !crate::master::id_draw_repeated(h, cfg, a),
{
    reveal(owed_new);
}

/// The slot at a clock read's view `i`, queued or not, with no redraw armed: no ID owed by the acts its life had then.
#[verifier::spinoff_prover]
proof fn lemma_new_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_counted(run[i], c),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        units[i] is Observe,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        crate::id_quiet::id_still(run[i].slots[c].q, run[i].hist, cfg, ms[j], whole_of(run, units, i)[j]),
{
    hide(server_ok_run);
    hide(lives_told);
    lemma_view_lives(h, cfg, run, units, ls, ms, i);
    assert(crate::dropped::slot_sound(run[i].slots[c].q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    crate::home_streams::lemma_ours_at(h, cfg, run, units, ls, ms, i, c, x);
    crate::rest_held::lemma_again_at(h, cfg, run, units, ms, i, c, x);
}

/// An open connection, queued or not, that holds the IDs it wants owes no new one at a clock read.
#[verifier::spinoff_prover]
proof fn lemma_full(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        accounts_woven(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        full_duty(t.r.views[k], c, h, cfg, ms[j], pos(t.r, k), d),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        false,
{
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units) = (t.run, t.units);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(life_timed(h, ls[j]) && ms.len() == ls.len()) by {
        reveal(accounts_woven);
        reveal(same_lives);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    assert(run[i] == v && run[i].hist == h.take(n));
    lemma_led_longer(h, cfg, run, units, i, j);
    let until = timer_of(v, c);
    assert(owed_new(h.take(n), cfg, ms[j], a, until, d)) by {
        reveal(owing);
        reveal(owed_new);
    }
    lemma_new_owed(h.take(n), cfg, ms[j], a, until, d);
    lemma_sent_read(h, cfg, run, units, ls, i, c, j);
    if v.slots[c].q.h3s.conn.cids.local_cids.pending_spec().len() == 0 {
        lemma_view_lives(h, cfg, run, units, ls, ms, i);
        crate::moved_ids::lemma_unwanted_at(h, cfg, run, units, ms, i, c);
        return;
    }
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    lemma_new_here(h, cfg, run, units, ls, ms, j, c, i, x);
    reveal(crate::id_quiet::id_still);
}

/// `queued_duty` at view `i`, by the acts the slot's life had then.
#[verifier::opaque]
spec fn owed_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    crate::resting::sent_duty(h, cfg, l, a, d) && owes(h, cfg, l, a, until, d)
}

/// So for `again_owed`.
#[verifier::opaque]
spec fn owed_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    crate::resting::again_duty(h, cfg, l, a, d) && owes(h, cfg, l, a, until, d)
}

/// Any slot of a life that is led at a clock read: it sent all it could, and could wait for what waits for time unless that has come.
#[verifier::spinoff_prover]
proof fn lemma_sent_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        clock_next(run, units, i),
        run[i].hist.len() < h.len() && h[run[i].hist.len() as int] is Clock,
        leads(run, units, i, c, j),
    ensures
        0 <= i < units.len() && units[i] is Observe,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_sent(run[i], c),
        crate::settled::slot_counted(run[i], c),
        !slot_due(run[i], c, run[i].last_now) ==> crate::settled::slot_waited(run[i], c, timer_of(run[i], c)),
{
    lemma_clocked_unit(h, cfg, run, units, i);
    let slept = choose|slept: Option<Option<u64>>| #[trigger] crate::settled::clocked_ok(run[i], slept);
    assert(run[i].slots.contains_key(c) && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j) by {
        crate::turn_lives::lemma_slot_ticks(h, cfg, run, units, ls, i, c);
    }
    crate::settled::lemma_sent_slot(run[i], slept, c);
}

#[verifier::spinoff_prover]
proof fn lemma_sent_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_sent(run[i], c),
        !slot_due(run[i], c, run[i].last_now) ==> crate::settled::slot_waited(run[i], c, timer_of(run[i], c)),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, j, x),
        owed_sent(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), d),
    ensures
        d is Wake && slot_due(run[i], c, run[i].last_now),
{
    hide(server_ok_run);
    hide(lives_told);
    reveal(owed_sent);
    if !(d is Wake && slot_due(run[i], c, run[i].last_now)) {
        lemma_view_lives(h, cfg, run, units, ls, ms, i);
        crate::resting::lemma_sent_told(h, cfg, run, units, ls, ms, i, c, x, timer_of(run[i], c), d);
    }
}

/// Opened packets with no PATH_RESPONSE in them answer no challenge.
pub(crate) proof fn lemma_no_response(g: Seq<Ev>, h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>, n: int, x: Addr, data: Seq<u8>)
    requires
        stayed_till(h, l, a, n, x),
        b.is_prefix_of(a),
    ensures
        times_in(frames_in(g, b), SpecFrame::PathResponse(data)) == 0,
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_no_response(g, h, l, a, b.drop_last(), n, x, data);
        let fs = frames_in(g, b.drop_last());
        assert(b.last() == a[b.len() - 1]);
        match b.last() {
            Act::Opened { at, p, .. } => {
                let more = frs(p.kind, p.pn, time_of(g, b), ev_peer(g[at]), p.frames);
                assert forall|i: int| 0 <= i < more.len() implies !((#[trigger] more[i]).f is PathResponse) by {
                    assert(more[i].f == p.frames[i]);
                }
                lemma_none_added(fs, more, SpecFrame::PathResponse(data));
            },
            _ => {
                assert(frames_in(g, b) =~= fs);
            },
        }
    }
}

proof fn lemma_none_added(fs: Seq<Fr>, more: Seq<Fr>, f: SpecFrame)
    requires
        forall|i: int| 0 <= i < more.len() ==> (#[trigger] more[i]).f != f,
    ensures
        times_in(fs + more, f) == times_in(fs, f),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(fs + more =~= fs);
    } else {
        lemma_none_added(fs, more.drop_last(), f);
        assert((fs + more).drop_last() =~= fs + more.drop_last());
        assert((fs + more).last() == more[more.len() - 1]);
    }
}

/// So the second challenge, which follows an answer (RFC 9000 §8.2.1), is not owed of a client that stayed.
proof fn lemma_no_wide(g: Seq<Ev>, cfg: SpecConfig, h: Seq<Ev>, l: Life, a: Seq<Act>, n: int, x: Addr, y: Addr)
    requires
        stayed_till(h, l, a, n, x),
    ensures
        !owes_wide(g, cfg, l, a, y),
{
    reveal(owes_wide);
    assert forall|m: int| 0 <= m < a.len() implies !#[trigger] challenged(g, a, m, y, true) by {
        assert forall|data: Seq<u8>| #[trigger] times_in(frames_in(g, a), SpecFrame::PathResponse(data)) == 0 by {
            lemma_no_response(g, h, l, a, a, n, x, data);
        }
    }
}

/// An open connection, queued or not, of a client that had not moved, owes none of `queued_duty` at a clock read, but what waits for time
/// where its timer is due.
#[verifier::spinoff_prover]
proof fn lemma_queued_sent(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        accounts_woven(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        queued_duty(h, cfg, ms[j], pos(t.r, k), d),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        keeps(t.r.views[k], c, d),
{
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units) = (t.run, t.units);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(life_timed(h, ls[j]) && ms.len() == ls.len()) by {
        reveal(accounts_woven);
        reveal(same_lives);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    assert(run[i] == v && run[i].hist == h.take(n));
    lemma_sent_read(h, cfg, run, units, ls, i, c, j);
    lemma_led_longer(h, cfg, run, units, i, j);
    lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    if d is Challenge {
        lemma_no_wide(h.take(n), cfg, h, ms[j], a, n, x, d->Challenge_0);
    }
    assert(owed_sent(h.take(n), cfg, ms[j], a, timer_of(v, c), d)) by {
        reveal(owing);
        reveal(owed_sent);
    }
    lemma_sent_here(h, cfg, run, units, ls, ms, j, c, i, x, d);
}

#[verifier::spinoff_prover]
proof fn lemma_again_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, i: int, x: Addr, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        crate::settled::slot_counted(run[i], c),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        units[i] is Observe,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, j, x),
        owed_again(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), d),
    ensures
        false,
{
    hide(server_ok_run);
    hide(lives_told);
    reveal(owed_again);
    lemma_view_lives(h, cfg, run, units, ls, ms, i);
    crate::resting::lemma_again_told(h, cfg, run, units, ls, ms, i, c, x, timer_of(run[i], c), d);
}

/// An open connection, queued or not, of a client that had not moved, owes none of `again_owed` at a clock read.
#[verifier::spinoff_prover]
proof fn lemma_again_sent(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        accounts_woven(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        again_owed(t.r.views[k], c, h, cfg, ms[j], pos(t.r, k), d),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        keeps(t.r.views[k], c, d),
{
    let (v, n, i) = (t.r.views[k], pos(t.r, k), t.at[k]);
    let (run, units) = (t.run, t.units);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    assert(life_timed(h, ls[j]) && ms.len() == ls.len()) by {
        reveal(accounts_woven);
        reveal(same_lives);
    }
    lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    let a = whole_of(run, units, i)[j];
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    assert(run[i] == v && run[i].hist == h.take(n));
    lemma_sent_read(h, cfg, run, units, ls, i, c, j);
    lemma_led_longer(h, cfg, run, units, i, j);
    lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    assert(owed_again(h.take(n), cfg, ms[j], a, timer_of(v, c), d)) by {
        reveal(owing);
        reveal(owed_again);
    }
    lemma_again_here(h, cfg, run, units, ls, ms, j, c, i, x, d);
}

/// The life that a slot leads at a view is one of that view's.
proof fn lemma_led_longer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        exists|c: ConnId| #[trigger] led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        0 <= j < led_of(run, units, i).0.ls.len(),
{
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
}

/// What is left of the premise, of one slot.
proof fn lemma_rest_here(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, c: ConnId, j: int, k: int, d: Duty)
    requires
        lives_asleep_rest(t, h, cfg, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        owing(h, cfg, ls[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        !uses(d) && !(t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open && (d is Close || settled_duty(h, cfg, ls[j], pos(t.r, k), t.r.views[k].backlog.contains(c), d)
            || hs_settled(h, cfg, ls[j], pos(t.r, k), t.r.views[k].slots[c].q, d) || queued_duty(h, cfg, ls[j], pos(t.r, k), d)
            || again_owed(t.r.views[k], c, h, cfg, ls[j], pos(t.r, k), d)
            || full_duty(t.r.views[k], c, h, cfg, ls[j], pos(t.r, k), d)
            || short_duty(t, c, k, d)
            || !t.r.views[k].backlog.contains(c) && rested_duty(h, cfg, ls[j], pos(t.r, k), d))) && !(d is Close && (crate::gone::peer_end(t.r.views[k].slots[c].q.h3s.conn) || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining || closed_in(t.r.views[k].slots[c].q.h3s.conn, d->Close_0))) && !(d is Close && (close_held(t.r.views[k].slots[c].q, h, cfg, ls[j], pos(t.r, k)) || space_out(t.r.views[k].slots[c].q, d->Close_0))) && !(d is Close && quic::api_spec::held::has_close(t.r.views[k].slots[c].q.h3s.conn.out_log)) && !(d is Close && t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed && (spoke_and_ended(h, cfg, ls[j], pos(t.r, k)) || took_and_ended(h, cfg, ls[j], pos(t.r, k)) || tls_shut(h, cfg, ls[j], pos(t.r, k)))) && !(d is Wake && t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed) && !(d is Wake && (t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining) && closed_first(h, cfg, ls[j], pos(t.r, k))) && !(d is Wake && (t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining && t.r.views[k].slots[c].q.h3s.conn.v_closes() == 0) && shut_by_packet(h, cfg, ls[j], pos(t.r, k))) && !(d is Wake && (t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining) && answered_at_once(h, cfg, ls[j], pos(t.r, k))) && !(d is Wake && (t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining) && !t.r.views[k].slots[c].q.h3s.conn.lc.lc.choice_spec() && shut_for_good(h, cfg, ls[j], pos(t.r, k))) && !(!(t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open) && !(d is Wake || d is Close) && (end_shown(t.r.views[k].slots[c].q.h3s.conn) || !unshown(h, cfg, ls[j], until_tick(ls[j], pos(t.r, k))->0, pos(t.r, k)) || done_for(h, cfg, ls[j], pos(t.r, k)) || free_held(t.r.views[k].slots[c].q, h, cfg, ls[j], pos(t.r, k)) || left_held(t.r.views[k].slots[c].q, h, cfg, ls[j], pos(t.r, k)))) ==> keeps(t.r.views[k], c, d),
        uses(d) ==> t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open || end_shown(t.r.views[k].slots[c].q.h3s.conn) || !unshown(
            h,
            cfg,
            ls[j],
            until_tick(ls[j], pos(t.r, k))->0,
            pos(t.r, k),
        ) || free_held(t.r.views[k].slots[c].q, h, cfg, ls[j], pos(t.r, k))
            || left_held(t.r.views[k].slots[c].q, h, cfg, ls[j], pos(t.r, k)),
{
    reveal(lives_asleep_rest);
    let (v, l) = (t.r.views[k], ls[j]);
    let n = v.hist.len() as int;
    assert(owing(h, cfg, l, n, timer_of(v, c), d));
}

/// What a slot owes at a clock read the server has in hand, from what is left of the premise.
#[verifier::spinoff_prover]
proof fn lemma_owed_in_hand(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        accounts_woven(h, cfg, ls),
        lives_asleep_rest(t, h, cfg, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
        !(d is Wake && t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed),
    ensures
        keeps(t.r.views[k], c, d) || may_leave(h.take(pos(t.r, k)), ms, until_tick(ms[j], pos(t.r, k))->0, d),
        uses(d) ==> keeps(t.r.views[k], c, d) && t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let v = t.r.views[k];
    let q = v.slots[c].q;
    if q.h3s.conn.v_phase_spec() is Open && d is Close {
        crate::uses_close::lemma_open_no_close(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && (crate::gone::peer_end(q.h3s.conn) || q.h3s.conn.v_phase_spec() is Draining) {
        lemma_shut_owes_none(t, h, cfg, ls, ms, j, c, k, d);
    }
    if d is Close && closed_in(q.h3s.conn, d->Close_0) {
        lemma_sent_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && close_held(q, h, cfg, ms[j], pos(t.r, k)) {
        lemma_held_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && d->Close_0 is Initial && quic::api_spec::held::has_close(q.h3s.conn.out_log) {
        crate::uses_initial::lemma_initial_close(t, h, cfg, ls, ms, j, c, k);
        if closed_in(q.h3s.conn, d->Close_0) {
            lemma_sent_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
        } else {
            lemma_space_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
        }
    }
    if d is Close && space_out(q, d->Close_0) {
        lemma_space_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && d->Close_0 is Handshake && quic::api_spec::held::has_close(q.h3s.conn.out_log)
        && !closed_in(q.h3s.conn, d->Close_0) && !space_out(q, d->Close_0) {
        crate::uses_held::lemma_closed_unoffered(t, h, cfg, ls, ms, j, c, k);
    }
    if d is Close && d->Close_0 is OneRtt && quic::api_spec::held::has_close(q.h3s.conn.out_log) && !space_out(q, d->Close_0) {
        crate::uses_initial::lemma_onertt_closed(t, h, cfg, ls, ms, j, c, k);
        lemma_sent_owes_none(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if !(q.h3s.conn.v_phase_spec() is Open) && !(d is Wake || d is Close) {
        if end_shown(q.h3s.conn) {
            lemma_shut_owes_none(t, h, cfg, ls, ms, j, c, k, d);
        } else if !unshown(h, cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0, pos(t.r, k)) {
            lemma_silent_owes_none(t, h, cfg, ls, ms, j, c, k, d);
        }
    }
    if free_held(q, h, cfg, ms[j], pos(t.r, k)) {
        crate::gone_free::lemma_free_held_done(t, h, cfg, ls, ms, j, c, k);
    }
    if left_held(q, h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::gone_left::lemma_left_done(t, h, cfg, ls, ms, j, c, k);
    }
    if !(q.h3s.conn.v_phase_spec() is Open) && !(d is Wake || d is Close) && done_for(h, cfg, ms[j], pos(t.r, k)) {
        let n = pos(t.r, k);
        crate::shut_silent::lemma_over_owes_none(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0, timer_of(v, c), d);
        reveal(owing);
    }
    if d is Close && q.h3s.conn.v_phase_spec() is Closed && spoke_and_ended(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_ended::lemma_ended_close(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && q.h3s.conn.v_phase_spec() is Closed && took_and_ended(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_took::lemma_took_close(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Close && q.h3s.conn.v_phase_spec() is Closed && tls_shut(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_tls::lemma_tls_close(t, h, cfg, ls, ms, j, c, k, d->Close_0);
    }
    if d is Wake && (q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining) && closed_first(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_wake::lemma_wake_closed(t, h, cfg, ls, ms, j, c, k);
        assert(d == Duty::Wake(d->Wake_0));
    }
    if d is Wake && (q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining && q.h3s.conn.v_closes() == 0) && shut_by_packet(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_drain::lemma_wake_drain(t, h, cfg, ls, ms, j, c, k);
        assert(d == Duty::Wake(d->Wake_0));
    }
    if d is Wake && (q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining) && !q.h3s.conn.lc.lc.choice_spec() && shut_for_good(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_drain::lemma_wake_drain(t, h, cfg, ls, ms, j, c, k);
        assert(d == Duty::Wake(d->Wake_0));
    }
    if d is Wake && (q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining) && answered_at_once(h, cfg, ms[j], pos(t.r, k)) {
        assert(one_clock(h)) by {
            reveal(accounts_woven);
        }
        crate::uses_drain::lemma_wake_answered(t, h, cfg, ls, ms, j, c, k);
        assert(d == Duty::Wake(d->Wake_0));
    }
    lemma_rest_here(t, h, cfg, ms, c, j, k, d);
    if q.h3s.conn.v_phase_spec() is Open && settled_duty(h, cfg, ms[j], pos(t.r, k), v.backlog.contains(c), d) {
        lemma_settled_done(t, h, cfg, ls, ms, j, c, k, d);
    } else if q.h3s.conn.v_phase_spec() is Open && queued_duty(h, cfg, ms[j], pos(t.r, k), d) {
        lemma_queued_sent(t, h, cfg, ls, ms, j, c, k, d);
    } else if q.h3s.conn.v_phase_spec() is Open && again_owed(v, c, h, cfg, ms[j], pos(t.r, k), d) {
        lemma_again_sent(t, h, cfg, ls, ms, j, c, k, d);
    } else if q.h3s.conn.v_phase_spec() is Open && !v.backlog.contains(c) && rested_duty(h, cfg, ms[j], pos(t.r, k), d) {
        lemma_unqueued_rested(t, h, cfg, ls, ms, j, c, k, d);
    } else if q.h3s.conn.v_phase_spec() is Open && full_duty(v, c, h, cfg, ms[j], pos(t.r, k), d) {
        lemma_full(t, h, cfg, ls, ms, j, c, k, d);
    } else if q.h3s.conn.v_phase_spec() is Open && short_duty(t, c, k, d) {
        lemma_short(t, h, cfg, ls, ms, j, c, k, d);
    }
    if q.h3s.conn.v_phase_spec() is Open && hs_settled(h, cfg, ms[j], pos(t.r, k), q, d) {
        lemma_hs_done(t, h, cfg, ls, ms, j, c, k, d);
    }
    if uses(d) {
        if q.h3s.conn.v_phase_spec() is Open {
            if !v.backlog.contains(c) {
                lemma_unqueued_used(t, h, cfg, ls, ms, j, c, k, d);
            }
        } else if end_shown(q.h3s.conn) {
            lemma_shut_owes_none(t, h, cfg, ls, ms, j, c, k, d);
        } else if !free_held(q, h, cfg, ms[j], pos(t.r, k)) && !left_held(q, h, cfg, ms[j], pos(t.r, k)) {
            lemma_silent_owes_none(t, h, cfg, ls, ms, j, c, k, d);
        }
    }
}

/// A Closed slot is on the backlog ring at every view: its teardown is work (`units::work_due`), so the server has its end in hand.
proof fn lemma_closed_queued(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        d is Wake,
    ensures
        keeps(t.r.views[k], c, d),
{
    hide(server_ok_run);
    let v = t.r.views[k];
    assert(over_all(t.r, h) && woven_at_ok(t)) by {
        reveal(told_ok);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1 && view_sound(v)) by {
        reveal(over_all);
    }
    assert(t.run[t.at[k]] == v) by {
        reveal(woven_at_ok);
    }
    assert(v.slots.contains_key(c));
    assert(work_due(v.slots[c].q)) by {
        reveal(work_due);
    }
}

/// One that is no longer open and shows its end owes only its close and to wake, and one the client closed or reset owes no `Close` (`shut_owes`).
#[verifier::spinoff_prover]
proof fn lemma_shut_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        end_shown(t.r.views[k].slots[c].q.h3s.conn),
        !(d is Wake || d is Close) || d is Close && (crate::gone::peer_end(t.r.views[k].slots[c].q.h3s.conn) || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    hide(server_ok_run);
    let (v, n) = (t.r.views[k], pos(t.r, k));
    assert(over_all(t.r, h) && woven_at_ok(t) && server_ok_run(h, cfg, t.run, t.units)) by {
        reveal(told_ok);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    lemma_step_in(t.r, h, k);
    lemma_clock_unit(t, h, cfg, k);
    assert(t.run[t.at[k]] == v) by {
        reveal(woven_at_ok);
    }
    assert(lives_are(t.run, t.units, ls) && same_lives(ls, ms) && ticks_all(h, ls) && life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    crate::shut_owes::lemma_shut_ending(h, cfg, t.run, t.units, ls, ms, t.at[k], c, j);
    reveal(owing);
}

/// One that logged a close in a space owes none there.
#[verifier::spinoff_prover]
proof fn lemma_sent_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        closed_in(t.r.views[k].slots[c].q.h3s.conn, pk),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    hide(server_ok_run);
    let (v, n) = (t.r.views[k], pos(t.r, k));
    assert(over_all(t.r, h) && woven_at_ok(t) && server_ok_run(h, cfg, t.run, t.units)) by {
        reveal(told_ok);
    }
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    lemma_step_in(t.r, h, k);
    lemma_clock_unit(t, h, cfg, k);
    assert(t.run[t.at[k]] == v) by {
        reveal(woven_at_ok);
    }
    assert(lives_are(t.run, t.units, ls) && same_lives(ls, ms) && ticks_all(h, ls) && life_timed(h, ms[j])) by {
        reveal(told_ok);
    }
    crate::shut_owes::lemma_close_sent_in(h, cfg, t.run, t.units, ls, ms, t.at[k], c, j, pk);
    reveal(owing);
}

/// Nor does one that shows no end, but is ending by its acts or lapsed (`shut_silent`).
#[verifier::spinoff_prover]
proof fn lemma_silent_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_told(h, cfg, ls),
        accounts_woven(h, cfg, ls),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        !(t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !unshown(h, cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0, pos(t.r, k)),
        !(d is Wake || d is Close),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
{
    hide(server_ok_run);
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j]) && life_timed(h, ls[j])) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert(one_clock(h)) by {
        reveal(accounts_woven);
    }
    assert(ms == crate::woven::whole(t.run, t.units, ls)) by {
        reveal(told_ok);
    }
    crate::shut_silent::lemma_shut_none(h, cfg, t.run, t.units, ls, ms, t.at[k], c, j, timer_of(t.r.views[k], c), d);
    reveal(owing);
}

/// The same of every duty: a Closed connection's end is in hand on the ring, and the premise does not ask it.
#[verifier::spinoff_prover]
proof fn lemma_in_hand(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        accounts_woven(h, cfg, ls),
        lives_asleep_rest(t, h, cfg, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        keeps(t.r.views[k], c, d) || may_leave(h.take(pos(t.r, k)), ms, until_tick(ms[j], pos(t.r, k))->0, d),
        uses(d) ==> t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    if d is Wake && t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed {
        lemma_closed_queued(t, h, cfg, ls, ms, j, c, k, d);
    } else {
        lemma_owed_in_hand(t, h, cfg, ls, ms, j, c, k, d);
    }
}

/// **`lives_asleep` from what is left of it.**
#[verifier::spinoff_prover]
pub proof fn lemma_lives_asleep(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        crate::flushed::polls_end(t.run, t.units, 0, t.units.len() as int),
        accounts_woven(h, cfg, ls),
        lives_asleep_rest(t, h, cfg, ms),
    ensures
        lives_asleep(t, h, cfg, ms),
{
    reveal(lives_asleep);
    assert forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) implies {
        let (v, l) = (t.r.views[k], ms[j]);
        let n = v.hist.len() as int;
        &&& {
            ||| asleep_ok_in(h.take(n), cfg, ms, l, until_tick(l, n)->0, timer_of(v, c))
            ||| (v.backlog.contains(c) || slot_due(v, c, v.last_now)) && rests(h, cfg, ms, l, v, c)
        }
        &&& !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) ==> forall|d: Duty| uses(d) ==> !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d)
    } by {
        lemma_view_at(t, h, cfg, ls, ms, j, c, k);
        let (v, l) = (t.r.views[k], ms[j]);
        let n = v.hist.len() as int;
        assert(rests(h, cfg, ms, l, v, c)) by {
            reveal(rests);
            assert forall|d: Duty| #[trigger] owing(h, cfg, l, n, timer_of(v, c), d) implies keeps(v, c, d) || may_leave(h.take(n), ms, until_tick(l, n)->0, d) by {
                lemma_in_hand(t, h, cfg, ls, ms, j, c, k, d);
            }
        }
        if !asleep_ok_in(h.take(n), cfg, ms, l, until_tick(l, n)->0, timer_of(v, c)) {
            let d = choose|d: Duty| #[trigger] owes(h.take(n), cfg, l, until_tick(l, n)->0, timer_of(v, c), d) && !may_leave(
                h.take(n), ms, until_tick(l, n)->0, d);
            assert(owing(h, cfg, l, n, timer_of(v, c), d)) by { reveal(owing) }
            lemma_in_hand(t, h, cfg, ls, ms, j, c, k, d);
        }
        assert forall|d: Duty| !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) && uses(d) implies !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d) by {
            if owing(h, cfg, l, n, timer_of(v, c), d) {
                lemma_in_hand(t, h, cfg, ls, ms, j, c, k, d);
            }
        }
    }
}

} // verus!
