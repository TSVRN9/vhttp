//! What waits in a connection's queue before a request it owes an answer (`moves`): bytes of another response, that the client's credit or
//! a window holds back. So in the acts' words the connection is `clogged`, and the master's duty to answer rests: at a clock read where a
//! response is owed and could go out, no output waits before it (`lemma_none_ahead`). quic says it of the queue
//! (`h3s_waits::lemma_entry_waits`): between calls no entry is dead, for each pump drops those of streams reset
//! (docs/rca/2026-12-26-dead-entries-hold-replies.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::lemma_blind_owed;
use crate::credit::{bare, lemma_high, lemma_out_log};
use crate::dropped::slot_sound;
use crate::exact::*;
use crate::fair::Run;
use crate::h3_run::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::no_reply_lost::lemma_asks_none;
use crate::owed::*;
use crate::replies::lemma_held_on;
use crate::soon::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::wrote::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_rx::{conn_rx_run, rx_run_one};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::grants::rfc_high;
use quic::conn::v_send_ended;
use quic::frame::SpecFrame;
use quic::h3_server_api::h3s_held_ok;
use quic::rfc_conn::log_frames;
use quic::route::ConnId;
use quic::streams::stop_asked;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::rested::{lemma_pumped_fed, pumped};

verus! {

/// A connection owed an answer has a request that HTTP/3 heard, so HTTP/3 runs.
#[verifier::spinoff_prover]
proof fn lemma_runs(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        owed_reply(h, cfg, l.acts, id) is Some,
    ensures
        q.h3s.started,
{
    reveal(known);
    lemma_open_heard(h, cfg, l, q, id);
    lemma_asks_none(cfg, q.h3s.v_heard(id));
    let v = q.h3s;
    assert(v.v_heard(id) == (v.heard)(id));
    reveal(held);
    assert(quic::h3s_tops::top_one(v.h3, (v.emitted)(id), (v.heard)(id), id)) by { reveal(quic::h3s_tops::tops_ok) }
}

/// The client asked in the acts that stream `x` stop: our sending part of it has ended.
#[verifier::spinoff_prover]
proof fn lemma_stop_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, x: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        x % 4 == 0,
        stopped_by(frames_in(h, l.acts), x),
    ensures
        v_send_ended(q.h3s.conn, x),
{
    let (g, fs, c) = (frames_in(h, l.acts), got_frames(q.log, 0), q.h3s.conn);
    assert(slot_told(h, cfg, l, q) && streams_took_log(c, q.log)) by { reveal(known) }
    lemma_told_frames(h, cfg.chains, l, q.log);
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == x);
    assert(bare(g)[i] == g[i].f);
    assert(fs == bare(g));
    assert(stop_asked(fs, x));
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, c, fs);
    assert(conn_rx_run(c0, c, fs)) by { reveal(streams_took_log) }
    assert(rx_run_one(c0, c, fs, x)) by { reveal(conn_rx_run) }
}

/// Bytes of the response on stream `x` wait to be sent (`master::clogged`).
#[verifier::opaque]
pub open spec fn resp_waits(h: Seq<Ev>, l: Life, a: Seq<Act>, x: u64) -> bool {
    x % 4 == 0 && l.out.contains_key(x) && was_replied(a, x) && !stream_stopped(h, a, x) && high(frames_out(h, a), x) < l.out[x].len()
}

/// Output that waits is a response's, whose bytes were not all sent.
#[verifier::spinoff_prover]
proof fn lemma_waits_clogs(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, x: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        x % 4 == 0,
        !v_send_ended(q.h3s.conn, x),
        rfc_high(log_frames(q.h3s.conn.v_out_log()), x) < q.h3s.v_emitted(x).len(),
        forall|k: int| 0 <= k < log_frames(q.h3s.conn.v_out_log()).len() ==> !(#[trigger] log_frames(q.h3s.conn.v_out_log())[k] matches SpecFrame::ResetStream {
            stream_id,
            ..
        } && stream_id == x),
    ensures
        resp_waits(h, l, l.acts, x),
{
    let s = frames_out(h, l.acts);
    let fs = log_frames(q.h3s.conn.v_out_log());
    assert(bare(s) == fs) by {
        reveal(known);
        lemma_out_log(h, l.acts, q.h3s.conn.v_out_log());
    }
    lemma_high(s, x);
    lemma_out_of(q);
    assert(q.h3s.v_emitted(x) == (q.h3s.emitted)(x));
    assert(l.out == out_of(q) && was_replied(l.acts, x)) by {
        reveal(known);
        lemma_open_owed(h, cfg, l, q, x);
    }
    assert(!reset_by(s, x)) by {
        if reset_by(s, x) {
            let i = choose|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == x);
            assert(fs[i] == s[i].f);
        }
    }
    if stopped_by(frames_in(h, l.acts), x) {
        lemma_stop_ends(h, cfg, l, q, x);
    }
    assert(high(s, x) == rfc_high(fs, x));
    assert(l.out.contains_key(x));
    assert(l.out[x] == (q.h3s.emitted)(x));
    assert(high(s, x) < l.out[x].len());
    assert(!stream_stopped(h, l.acts, x));
    reveal(resp_waits);
}

/// Between turns, if output other than a GOAWAY waits on an open connection that owes an answer, a response's bytes are held back.
#[verifier::spinoff_prover]
pub proof fn lemma_blocked_clogs(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        slot_sound(q),
        pumped(q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        owed_reply(h, cfg, l.acts, id) is Some,
        !q.h3s.v_idle_spec(),
    ensures
        exists|x: u64| #[trigger] resp_waits(h, l, l.acts, x),
{
    lemma_runs(h, cfg, l, q, id);
    lemma_pumped_fed(q.h3s);
    let v = q.h3s;
    let i = choose|i: int| 0 <= i < v.pending.len() && (#[trigger] v.pending[i]).id != 3;
    assert(h3s_held_ok(v) && quic::api_spec::h3s_view::pend_live(v.conn, v.pending) && conn_inv(v.conn)) by { reveal(slot_sound) }
    quic::h3s_waits::lemma_entry_waits(v, i);
    lemma_waits_clogs(h, cfg, l, q, v.pending[i].id);
}

/// Acts that differ in loss recovery's alone, and a life that has written no less.
#[verifier::spinoff_prover]
proof fn lemma_clogged_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, x: u64)
    requires
        resp_waits(h, l, a, x),
        strip(a) == strip(b),
        starts(a) && starts(b),
        x % 4 == 0 && l.out.contains_key(x) ==> m.out.contains_key(x) && m.out[x] == l.out[x],
    ensures
        clogged(h, m, b),
{
    reveal(resp_waits);
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_owed(h, cfg, l, l, a, b, x);
    assert(was_replied(b, x) && !stream_stopped(h, b, x) && high(frames_out(h, b), x) < m.out[x].len());
}

/// A clogged connection does not owe the response now.
proof fn lemma_clogged_rests(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, k: int, id: u64)
    requires
        owed_at(r, h, cfg, l, Duty::Reply(id), k),
    ensures
        until_tick(l, pos(r, k)) matches Some(a) && !clogged(h.take(pos(r, k)), l, a),
{
    reveal(owed_at);
}

proof fn lemma_owed_debt(r: Run, h: Seq<Ev>, cfg: SpecConfig, l: Life, k: int, id: u64)
    requires
        owed_at(r, h, cfg, l, Duty::Reply(id), k),
    ensures
        reads_at(r, k) && in_debt(h, cfg, l, pos(r, k), Duty::Reply(id)),
{
    reveal(owed_at);
}

proof fn lemma_debt_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        debt(h, cfg, l, a, until, Duty::Reply(id)),
    ensures
        owed_reply(h, cfg, a, id) is Some,
{
}

/// **No output waits before a response that is owed and could go out**, at any clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_none_ahead(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        owed_at(t.r, h, cfg, ms[j], Duty::Reply(id), k),
    ensures
        t.r.views[k].slots[c].q.h3s.v_idle_spec(),
{
    let d = Duty::Reply(id);
    let n = pos(t.r, k);
    lemma_owed_debt(t.r, h, cfg, ms[j], k, id);
    lemma_view_known(t, h, cfg, ls, ms, j, c, k, d);
    if !t.r.views[k].slots[c].q.h3s.v_idle_spec() {
        lemma_ahead_clogs(t, h, cfg, ls, ms, j, c, k, id);
        lemma_clogged_rests(t.r, h, cfg, ms[j], k, id);
    }
}

/// Output that waits before a response that is owed clogs the connection: from what is said of it at the step (`soon::lemma_view_at`), open.
#[verifier::spinoff_prover]
pub proof fn lemma_ahead_clogs(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        !t.r.views[k].slots[c].q.h3s.v_idle_spec(),
        ({
            let (q, l, n) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j], pos(t.r, k));
            &&& known(h.take(n), cfg, l, q) && slot_sound(q) && pumped(q.h3s)
            &&& q.h3s.conn.v_phase_spec() is Open
            &&& until_tick(ms[j], n) matches Some(a) && debt(h.take(n), cfg, ms[j], a, Some(ev_now(h[n])), Duty::Reply(id)) && strip(a) == strip(l.acts)
                && starts(a) && starts(l.acts)
        }),
    ensures
        until_tick(ms[j], pos(t.r, k)) matches Some(a) && clogged(h.take(pos(t.r, k)), ms[j], a),
{
    let n = pos(t.r, k);
    let (q, l) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j]);
    let a = until_tick(ms[j], n)->0;
    lemma_debt_reply(h.take(n), cfg, ms[j], a, Some(ev_now(h[n])), id);
    lemma_unread_same(h.take(n), a, l.acts, id);
    lemma_blind_owed(h.take(n), cfg, ms[j], ms[j], a, l.acts, id);
    lemma_blocked_clogs(h.take(n), cfg, l, q, id);
    let x = choose|x: u64| #[trigger] resp_waits(h.take(n), l, l.acts, x);
    lemma_held_on(t, h, cfg, ls, ms, j, c, k);
    lemma_clogged_same(h.take(n), cfg, l, ms[j], l.acts, a, x);
}

} // verus!
