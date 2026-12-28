//! Clause E2 of the master statement (docs/master-theorem.md) for what was received: when the server waits, no open connection owes a
//! `Tls`, `Read` or `Fin` duty of `master::progress`. TLS was handed every CRYPTO byte that came in order, and HTTP/3 has read of each
//! stream every byte that came in order and its end. The wait is one the history has (`Ev::Clock`'s `slept`), and the acts are those of
//! the lives of the run (`exact::led_of`). quictls says it of a connection with no work left (`rested::all_used`); the server waits only
//! when none has any (`requests::at_rest`, in `theorem::observe_ok`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::fed::{lemma_crypto_norm, lemma_crypto_raw, lemma_read_norm, lemma_read_raw};
use crate::h3_run::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::owed::*;
use crate::requests::at_rest;
use crate::theorem::*;
use crate::units::work_due;
use crate::why_run::*;
use quic::api::conn::conn_inv;
use quic::h3s_rxall::h3s_read;
use quic::payload::PacketKind;
use quic::reassembly::{lemma_contiguous_exists, rfc_contiguous, rfc_prefix, rfc_received};
use quic::route::ConnId;
use quic::recv_stream::rfc_recv;
use quic::streams::{chunks_in, cut_off, fin_in, had_all, is_rst, rst_in};
use quictls::api_spec::qs_tls::read_of;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_ate::ate;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::{level_kind, TlsCall};
use quictls::rested::{all_used, lemma_all_used, lemma_pumped_accept, lemma_pumped_step, pumped, read_all};
use tls::flight::Level;

verus! {

// =====================================================================================================================
// Every connection has fed HTTP/3 what its streams made
// =====================================================================================================================

/// `quictls::rested::pumped` of every connection.
#[verifier::opaque]
pub open spec fn all_pumped(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> pumped(s.slots[c].q.h3s)
}

#[verifier::spinoff_prover]
proof fn lemma_pumped_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        all_pumped(run[i]),
    ensures
        all_pumped(run[i + 1]),
{
    reveal(all_pumped);
    lemma_run_moved(h, cfg, run, units, i);
    let (old, new) = (run[i], run[i + 1]);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies pumped(new.slots[c].q.h3s) by {
        if old.slots.contains_key(c) {
            let (a, b) = (old.slots[c].q, new.slots[c].q);
            assert(conn_moved(cert_names(old.cfg), a, b));
            if a != b {
                assert(quictls::why_known::one_call(a, b));
                lemma_pumped_step(a, b);
            }
        } else {
            let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[i], new, c);
            lemma_pumped_accept(d, 0, now, r, tp, new.slots[c].q, ev);
        }
    }
}

/// At every view of a run.
pub proof fn lemma_all_pumped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_pumped(run[k]),
    decreases k,
{
    if k > 0 {
        lemma_all_pumped(h, cfg, run, units, k - 1);
        lemma_pumped_on(h, cfg, run, units, k - 1);
    } else {
        reveal(all_pumped);
    }
}

// =====================================================================================================================
// One connection and its life
// =====================================================================================================================

/// The acts `a` of `l` leave none of what was received unused.
#[verifier::opaque]
pub open spec fn none_unused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    &&& forall|lv: Level, n: nat| !#[trigger] owes(h, cfg, l, a, until, Duty::Tls(lv, n))
    &&& forall|id: u64, n: nat| !#[trigger] owes(h, cfg, l, a, until, Duty::Read(id, n))
    &&& forall|id: u64| !#[trigger] owes(h, cfg, l, a, until, Duty::Fin(id))
}

/// Of the CRYPTO streams, and of the streams the client sends on, nothing that came in order by the acts `a` is left: it says this of the
/// history and the acts alone, whichever life has them.
#[verifier::opaque]
pub open spec fn all_taken(h: Seq<Ev>, a: Seq<Act>) -> bool {
    let g = frames_in(h, a);
    &&& forall|lv: Level| #[trigger] tls_fed(a, lv) >= in_order_of(crypto_chunks(g, kind_at(lv))).len()
    &&& forall|id: u64| id % 2 == 0 && !(#[trigger] h3_read(a, id)).1 ==> dropped(g, id) || h3_read(a, id).0 >= bytes_in(g, id).len() && !ended_at(
        g, id, h3_read(a, id).0)
}

pub proof fn lemma_no_tls_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, lv: Level, n: nat)
    requires
        all_taken(h, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Tls(lv, n)),
{
    reveal(all_taken);
}

pub proof fn lemma_no_read_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        all_taken(h, a),
    ensures
        !(owes(h, cfg, l, a, until, Duty::Read(id, n)) && !h3_read(a, id).1),
{
    reveal(all_taken);
}

pub proof fn lemma_no_fin_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        all_taken(h, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Fin(id)),
{
    reveal(all_taken);
}

/// So no life with these acts owes any of the three duties.
pub proof fn lemma_taken_unused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        all_taken(h, a),
    ensures
        none_unused(h, cfg, l, a, until),
{
    assert forall|lv: Level, n: nat| !#[trigger] owes(h, cfg, l, a, until, Duty::Tls(lv, n)) by {
        lemma_no_tls_due(h, cfg, l, a, until, lv, n);
    }
    assert forall|id: u64, n: nat| !(#[trigger] owes(h, cfg, l, a, until, Duty::Read(id, n)) && !h3_read(a, id).1) by {
        lemma_no_read_due(h, cfg, l, a, until, id, n);
    }
    assert forall|id: u64| !#[trigger] owes(h, cfg, l, a, until, Duty::Fin(id)) by {
        lemma_no_fin_due(h, cfg, l, a, until, id);
    }
    reveal(none_unused);
}

/// The bytes there in order are as many as the contiguous ones.
pub proof fn lemma_order_len(ins: Seq<(nat, Seq<u8>)>)
    ensures
        in_order_of(ins).len() == rfc_contiguous(rfc_received(ins)),
{
}

/// What the log says arrived for TLS and was read, the acts say.
pub proof fn lemma_tls_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, lv: Level)
    requires
        slot_told(h, cfg, l, q),
    ensures
        tls_fed(l.acts, lv) == read_of(q.log, lv).len(),
        in_order_of(crypto_chunks(frames_in(h, l.acts), kind_at(lv))).len() == rfc_contiguous(rfc_received(got_crypto(q.log, level_kind(lv)))),
{
    reveal(told_by);
    let (x, k) = (raw(h, l.acts), kind_at(lv));
    assert(k == level_kind(lv));
    lemma_crypto_raw(h, l.acts, k);
    lemma_crypto_norm(x, k);
    lemma_crypto_norm(q.log, k);
    lemma_read_raw(h, l.acts, lv);
    lemma_read_norm(x, lv);
    lemma_read_norm(q.log, lv);
    lemma_order_len(got_crypto(q.log, k));
}

proof fn lemma_no_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, lv: Level)
    requires
        slot_told(h, cfg, l, q),
        ate(q.log, lv),
    ensures
        tls_fed(l.acts, lv) >= in_order_of(crypto_chunks(frames_in(h, l.acts), kind_at(lv))).len(),
{
    lemma_tls_told(h, cfg, l, q, lv);
}

/// The client reset stream `id` by the acts exactly if the log says so.
pub proof fn lemma_bare_reset(g: Seq<Fr>, id: u64)
    ensures
        reset_by(g, id) == rst_in(bare(g), id),
{
    let b = bare(g);
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f == b[i] by {}
    if rst_in(b, id) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches quic::frame::SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
        assert(g[i].f == b[i]);
    }
}

/// A reset that cut the stream off in the connection lets its bytes go unread by the acts.
pub proof fn lemma_cut_dropped(g: Seq<Fr>, id: u64)
    requires
        cut_off(rfc_recv(id, 0, Seq::empty()), bare(g), id),
    ensures
        dropped(g, id),
{
    reveal(cut_off);
    let (r0, b) = (rfc_recv(id, 0, Seq::empty()), bare(g));
    let i = choose|i: int| 0 <= i < b.len() && is_rst(#[trigger] b[i], id) && !had_all(r0, b.take(i), id);
    assert(g[i].f == b[i]);
    let c = g.take(i);
    if whole_in(c, id) {
        assert(bare(c) =~= b.take(i));
        crate::uncut::lemma_whole_had(c, id);
    }
}

proof fn lemma_no_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        slot_told(h, cfg, l, q),
        h3_at(l.acts, q),
        q.h3s.conn.v_phase_spec() is Open,
        read_all(q, id),
    ensures
        ({
            let (g, r) = (frames_in(h, l.acts), h3_read(l.acts, id));
            id % 2 == 0 && !r.1 ==> dropped(g, id) || r.0 >= bytes_in(g, id).len() && !ended_at(g, id, r.0)
        }),
{
    let g = frames_in(h, l.acts);
    lemma_told_frames(h, cfg.chains, l, q.log);
    lemma_bare_chunks(g, id);
    if cut_off(rfc_recv(id, 0, Seq::empty()), bare(g), id) {
        lemma_cut_dropped(g, id);
    }
    lemma_bare_end(g, id, h3_read(l.acts, id).0);
    lemma_order_len(chunks_in(bare(g), id));
    if id % 2 == 0 {
        assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    }
}

pub proof fn lemma_all_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        h3_at(l.acts, q),
        q.h3s.conn.v_phase_spec() is Open,
        !q.v_has_backlog_spec(),
        all_used(q),
    ensures
        all_taken(h, l.acts),
{
    reveal(all_taken);
    let (g, a) = (frames_in(h, l.acts), l.acts);
    assert forall|lv: Level| #[trigger] tls_fed(a, lv) >= in_order_of(crypto_chunks(g, kind_at(lv))).len() by {
        assert(ate(q.log, lv));
        lemma_no_tls(h, cfg, l, q, lv);
    }
    assert forall|id: u64| id % 2 == 0 && !(#[trigger] h3_read(a, id)).1 implies dropped(g, id) || h3_read(a, id).0 >= bytes_in(g, id).len() && !ended_at(
        g, id, h3_read(a, id).0) by {
        assert(read_all(q, id));
        lemma_no_read(h, cfg, l, q, id);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// Unit `k` records that the server had waited.
pub open spec fn slept_at(units: Seq<Unit>, k: int) -> Option<Option<u64>> {
    match units[k] {
        Unit::Observe { e: Ev::Clock { slept, .. } } => slept,
        _ => None,
    }
}

/// Connection `c` at view `k`, before the wait that ended by `until`: the life it leads left nothing unused.
#[verifier::opaque]
pub open spec fn used_at(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, until: Option<u64>) -> bool {
    let w = led_of(run, units, k).0;
    &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
    &&& none_unused(run[k].hist, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts, until)
}

/// Clause E2 of what is received, at every wait of the run (`story::accounted_by` has it).
#[verifier::opaque]
pub open spec fn used_told(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c)
            && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open ==> used_at(cfg, run, units, k, c, slept_at(units, k)->0)
}

/// What the wait of unit `k` found of connection `q`: nothing left to do, its own invariants kept, and HTTP/3 fed.
#[verifier::opaque]
pub open spec fn idle(q: SpecQuicServer) -> bool {
    &&& slot_sound(q)
    &&& !q.v_has_backlog_spec()
    &&& pumped(q.h3s)
    &&& quictls::api_spec::tls_broke::unbroken(q)
}

/// The server had nothing to do when it began the wait of unit `k`.
pub proof fn lemma_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
    ensures
        at_rest(run[k]),
        slots_sound(run[k]),
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
}

/// A slot that is flushed has no work left, and so is idle.
pub proof fn lemma_flushed_idle(s: SpecServer, w: World, c: ConnId)
    requires
        crate::settled::slot_flushed(s, c),
        all_pumped(s),
        all_led(s, w),
        w.who.contains_key(c),
    ensures
        idle(s.slots[c].q),
{
    hide(pumped);
    reveal(crate::settled::slot_flushed);
    let q = s.slots[c].q;
    assert(!q.v_has_backlog_spec()) by { reveal(work_due) }
    assert(pumped(q.h3s)) by { reveal(all_pumped) }
    assert(slot_sound(q)) by { reveal(crate::settled::slot_flushed) }
    assert(crate::why_run::led_ok(w.ls[w.who[c]], q)) by {
        reveal(all_led);
        reveal(crate::settled::slot_flushed);
    }
    reveal(idle);
}

proof fn lemma_idle(s: SpecServer, w: World, c: ConnId)
    requires
        at_rest(s),
        slots_sound(s),
        all_pumped(s),
        all_led(s, w),
        s.slots.contains_key(c),
        w.who.contains_key(c),
    ensures
        idle(s.slots[c].q),
{
    hide(pumped);
    let q = s.slots[c].q;
    assert(!work_due(q));
    assert(slot_sound(q)) by { reveal(slots_sound) }
    assert(!q.v_has_backlog_spec()) by { reveal(work_due) }
    assert(pumped(q.h3s)) by { reveal(all_pumped) }
    assert(crate::why_run::led_ok(w.ls[w.who[c]], q)) by { reveal(all_led) }
    reveal(idle);
}

/// Of one idle connection and its life.
#[verifier::spinoff_prover]
pub proof fn lemma_idle_used(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
        idle(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        all_taken(h, l.acts),
{
    hide(all_used);
    hide(pumped);
    reveal(idle);
    assert(slot_told(h, cfg, l, q) && h3_at(l.acts, q) && streams_took_log(q.h3s.conn, q.log)) by { reveal(known) }
    assert(quictls::api::qs_inv(q) && quic::api::conn::conn_inv(q.h3s.conn)) by { reveal(slot_sound) }
    lemma_all_used(q);
    lemma_all_taken(h, cfg, l, q);
}

/// Slot `c` at the wait of unit `k` is idle.
pub proof fn lemma_idle_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
    ensures
        idle(run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_all_pumped(h, cfg, run, units, k);
    lemma_led_known(h, cfg, run, units, k);
    lemma_waited(h, cfg, run, units, k);
    lemma_idle(run[k], led_of(run, units, k).0, c);
}

pub proof fn lemma_used_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        used_at(cfg, run, units, k, c, slept_at(units, k)->0),
        ({
            let w = led_of(run, units, k).0;
            all_taken(run[k].hist, w.ls[w.who[c]].acts)
        }),
{
    hide(server_ok_run);
    hide(led_of);
    hide(at_rest);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_cfg_at(h, cfg, run, units, k);
    lemma_all_pumped(h, cfg, run, units, k);
    lemma_led_known(h, cfg, run, units, k);
    lemma_waited(h, cfg, run, units, k);
    lemma_idle(s, w, c);
    let l = w.ls[w.who[c]];
    lemma_idle_used(s.hist, cfg, l, s.slots[c].q);
    lemma_taken_unused(s.hist, cfg, l, l.acts, slept_at(units, k)->0);
    reveal(used_at);
}

pub proof fn lemma_cfg_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].cfg == cfg,
{
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
}

pub proof fn lemma_used_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        used_told(cfg, run, units),
{
    hide(server_ok_run);
    reveal(used_told);
    assert forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c)
            && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies used_at(cfg, run, units, k, c, slept_at(units, k)->0) by {
        lemma_used_at(h, cfg, run, units, k, c);
    }
}

// =====================================================================================================================
// What TLS said
// =====================================================================================================================

/// While connection `q`, which leads life `l`, is open, the CRYPTO stream of each level it still has holds all that TLS said there,
/// so what `settled::owes_none` says of that stream (`v_crypto_out`: none of its bytes that may go waits) is said of TLS's messages.
pub open spec fn tls_queued(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    let c = q.h3s.conn;
    c.v_phase_spec() is Open ==> forall|k: PacketKind|
        !(k is OneRtt) && c.v_live(k) ==> #[trigger] c.v_crypto_written_spec(k) == tls_messages(tls(h, cfg, l, l.acts).1, level_of(k))
}

/// Connection `c` at view `k`.
#[verifier::opaque]
pub open spec fn queued_at(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let w = led_of(run, units, k).0;
    &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
    &&& tls_queued(run[k].hist, cfg, w.ls[w.who[c]], run[k].slots[c].q)
}

/// The half of `Duty::Crypto` that is TLS's, at every wait of the run (`story::accounted_by` has it).
#[verifier::opaque]
pub open spec fn queued_told(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c) ==> queued_at(cfg, run, units, k, c)
}

pub proof fn lemma_tls_queued(s: SpecServer, l: Life, q: SpecQuicServer)
    requires
        known(s.hist, s.cfg, l, q),
        slot_sound(q),
    ensures
        tls_queued(s.hist, s.cfg, l, q),
{
    let c = q.h3s.conn;
    crate::spoken::lemma_new_answers(s, l, q);
    assert(quictls::api_spec::qs_ate::all_queued(q)) by { reveal(slot_sound) }
    reveal(quictls::api_spec::qs_ate::all_queued);
    if c.v_phase_spec() is Open {
        assert forall|k: PacketKind| !(k is OneRtt) && c.v_live(k) implies #[trigger] c.v_crypto_written_spec(k) == tls_messages(
            tls(s.hist, s.cfg, l, l.acts).1, level_of(k)) by {
            crate::spoken::lemma_messages(quictls::api_spec::qs_tls::answers(q.log), k);
        }
    }
}

pub proof fn lemma_queued_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
        run[k].slots.contains_key(c),
    ensures
        queued_at(cfg, run, units, k, c),
{
    hide(server_ok_run);
    hide(led_of);
    hide(at_rest);
    hide(tls_queued);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_cfg_at(h, cfg, run, units, k);
    lemma_waited(h, cfg, run, units, k);
    assert(slot_sound(s.slots[c].q)) by { reveal(slots_sound) }
    lemma_tls_queued(s, w.ls[w.who[c]], s.slots[c].q);
    reveal(queued_at);
}

pub proof fn lemma_queued_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        queued_told(cfg, run, units),
{
    hide(server_ok_run);
    reveal(queued_told);
    assert forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c) implies queued_at(cfg, run, units, k, c) by {
        lemma_queued_at(h, cfg, run, units, k, c);
    }
}

} // verus!
