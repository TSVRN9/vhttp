//! What was received, at every clock read and not only at a wait (`moves::lives_asleep`): an open connection that is not in the backlog
//! owes no `Tls`, `Read`, `Fin` or `Reply` duty, and one in the backlog has such a duty in hand (`lemma_lives_asleep`). So the premise
//! left of `lives_asleep` (`lives_asleep_rest`) says of those four only what a connection that is no longer open owes, and shows no end.
//! An open connection owes no `Control` duty at any clock read either, nor, once the handshake is complete, CRYPTO data or a probe of the
//! handshake's packets (`settled_duty`, from `resting::lemma_control_at`). One not in the backlog whose client has not moved owes no
//! credit to send (`rest_credit`).
//! Before that, from the client's first Handshake packet on, `uses_hs` has the same of a client that had not moved (`hs_settled`).
//! The connection not in the backlog has no work left (`units::units_inv`): TLS and HTTP/3 have all that came (`used`), no request waits
//! for its answer (`requests`), and a response owed and not written is one for which the master asks none (`not_cut`) or waits behind
//! another (`held_back`).
#![allow(unused_imports)]
use vstd::prelude::*;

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
use crate::shut_owes::end_shown;
use crate::soon::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::units::work_due;
use crate::used::*;
use crate::uses_hs::{hs_settled, lemma_hs_done};
use crate::cut_run::{cut, lemma_cut, lemma_cut_lives};
use crate::home_begun::{begun_as, control_begun, lemma_begun_at, lemma_crypto_free};
use crate::home_rtt::tps_as;
use crate::resting::{lemma_control_at, lemma_run_len, lemma_tps_back};
use crate::rest_credit::{credit_quiet, lemma_credit_done};
use crate::slept::lemma_whole_tick;
use crate::woven::{lemma_wholes_upto, whole, whole_of, wholes};
use crate::lives::led;
use crate::outs::lives_told;
use crate::blind_rest::lemma_strip_reads;
use tls::flight::Level;
use crate::units::slot_due;
use crate::wake::timer_of;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::rested::{lemma_all_used, pumped};

verus! {

/// What the flushed output of a clock read settles already, of an open connection: HTTP/3's control stream is written, and once the
/// handshake is complete no CRYPTO data and no probe of the handshake's packets is owed; and of one not in the backlog (`queued`)
/// whose client has not moved, no credit to send (`rest_credit`).
pub open spec fn settled_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, queued: bool, d: Duty) -> bool {
    ||| d is Control
    ||| until_tick(l, n) matches Some(a) && past_handshake(h.take(n), cfg, l, a, d)
    ||| !queued && credit_quiet(h, cfg, l, n, d)
}

/// What is left of `lives_asleep`: at every clock read, what is sent, but for `settled_duty` and `uses_hs::hs_settled` of an open connection,
/// and what waits for time is owed only where the server has it in hand (`keeps`: a due timer); and a connection that is no longer open and shows none of its end (`shut_owes::end_shown`) owes
/// nothing of what it received.
#[verifier::opaque]
pub open spec fn lives_asleep_rest(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) ==> {
        let (v, l) = (t.r.views[k], ls[j]);
        let n = v.hist.len() as int;
/// What is left of `lives_asleep`: at every clock read, what is sent, but for `settled_duty` and `uses_hs::hs_settled` of an open connection,
/// and what waits for time is owed only where the server has it in hand (`keeps`: a due timer); and a connection that is no longer open and shows none of its end (`shut_owes::end_shown`) owes
/// nothing of what it received.
#[verifier::opaque]
pub open spec fn lives_asleep_rest(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) ==> {
        let (v, l) = (t.r.views[k], ls[j]);
        let n = v.hist.len() as int;
        &&& forall|d: Duty| !uses(d) && !(v.slots[c].q.h3s.conn.v_phase_spec() is Open && (settled_duty(h, cfg, l, n, v.backlog.contains(c), d) || hs_settled(
            h, cfg, l, n, v.slots[c].q, d))) && #[trigger] owing(h, cfg, l, n, timer_of(v, c), d) ==> keeps(v, c, d)
        &&& !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) ==> forall|d: Duty| uses(d) ==> !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d)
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

/// What is left of the premise, of one slot.
proof fn lemma_rest_here(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, c: ConnId, j: int, k: int, d: Duty)
    requires
        lives_asleep_rest(t, h, cfg, ls),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        owing(h, cfg, ls[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        !uses(d) && !(t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open && (settled_duty(h, cfg, ls[j], pos(t.r, k), t.r.views[k].backlog.contains(c), d) || hs_settled(
            h, cfg, ls[j], pos(t.r, k), t.r.views[k].slots[c].q, d))) ==> keeps(t.r.views[k], c, d),
        uses(d) ==> t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open || end_shown(t.r.views[k].slots[c].q.h3s.conn),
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
        lives_asleep_rest(t, h, cfg, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), d),
    ensures
        keeps(t.r.views[k], c, d),
        uses(d) ==> t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let v = t.r.views[k];
    let q = v.slots[c].q;
    lemma_rest_here(t, h, cfg, ms, c, j, k, d);
    if q.h3s.conn.v_phase_spec() is Open && settled_duty(h, cfg, ms[j], pos(t.r, k), v.backlog.contains(c), d) {
        lemma_settled_done(t, h, cfg, ls, ms, j, c, k, d);
    }
    if q.h3s.conn.v_phase_spec() is Open && hs_settled(h, cfg, ms[j], pos(t.r, k), q, d) {
        lemma_hs_done(t, h, cfg, ls, ms, j, c, k, d);
    }
    if uses(d) {
        if q.h3s.conn.v_phase_spec() is Open {
            if !v.backlog.contains(c) {
                lemma_unqueued_used(t, h, cfg, ls, ms, j, c, k, d);
            }
        } else {
            lemma_shut_owes_none(t, h, cfg, ls, ms, j, c, k, d);
        }
    }
}

/// One that is no longer open and shows its end owes nothing of what it received (`shut_owes`).
#[verifier::spinoff_prover]
proof fn lemma_shut_owes_none(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        end_shown(t.r.views[k].slots[c].q.h3s.conn),
        uses(d),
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

/// **`lives_asleep` from what is left of it.**
#[verifier::spinoff_prover]
pub proof fn lemma_lives_asleep(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        lives_asleep_rest(t, h, cfg, ms),
    ensures
        lives_asleep(t, h, cfg, ms),
{
    reveal(lives_asleep);
    assert forall|k: int, c: ConnId, j: int| reads_at(t.r, k) && #[trigger] leads(t.run, t.units, t.at[k], c, j) implies {
        let (v, l) = (t.r.views[k], ms[j]);
        let n = v.hist.len() as int;
        &&& {
            ||| asleep_ok(h.take(n), cfg, l, until_tick(l, n)->0, timer_of(v, c))
            ||| (v.backlog.contains(c) || slot_due(v, c, v.last_now)) && rests(h, cfg, l, v, c)
        }
        &&& !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) ==> forall|d: Duty| uses(d) ==> !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d)
    } by {
        lemma_view_at(t, h, cfg, ls, ms, j, c, k);
        let (v, l) = (t.r.views[k], ms[j]);
        let n = v.hist.len() as int;
        assert(rests(h, cfg, l, v, c)) by {
            reveal(rests);
            assert forall|d: Duty| #[trigger] owing(h, cfg, l, n, timer_of(v, c), d) implies keeps(v, c, d) by {
                lemma_owed_in_hand(t, h, cfg, ls, ms, j, c, k, d);
            }
        }
        if !asleep_ok(h.take(n), cfg, l, until_tick(l, n)->0, timer_of(v, c)) {
            let d = choose|d: Duty| #[trigger] owes(h.take(n), cfg, l, until_tick(l, n)->0, timer_of(v, c), d);
            assert(owing(h, cfg, l, n, timer_of(v, c), d)) by { reveal(owing) }
            lemma_owed_in_hand(t, h, cfg, ls, ms, j, c, k, d);
        }
        assert forall|d: Duty| !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) && !end_shown(v.slots[c].q.h3s.conn) && uses(d) implies !#[trigger] owing(
            h, cfg, l, n, timer_of(v, c), d) by {
            if owing(h, cfg, l, n, timer_of(v, c), d) {
                lemma_rest_here(t, h, cfg, ms, c, j, k, d);
            }
        }
    }
}

} // verus!
