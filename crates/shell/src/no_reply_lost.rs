//! Clause E2 of the master statement (docs/master-theorem.md) for the answers: when the server waits, no request that is here is
//! forgotten. On each request stream of an open connection whose bytes, as HTTP/3 has read them, are owed a response
//! (`master::http::owed_reply`), the response is written (`answered`), or our sending part of the stream was reset, for a reason
//! RFC 9114 or the client gives (`cut_off`), or bytes of an earlier answer wait for the client's credit (the glue's queue), and
//! the request with them.
//! quic says that no such stream is left silent (`h3s_quits`), and the server waits only when the application has answered every
//! request it was handed (`requests::at_rest`, in `theorem::observe_ok`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_run::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::owed::*;
use crate::requests::{at_rest, none_owed};
use crate::theorem::*;
use crate::used::{lemma_cfg_at, lemma_waited, slept_at};
use crate::wrote::*;
use h3::request::rfc_request_stream;
use quic::h3s_quits::{asks_none, h3s_quits_ok, not_left};
use quic::h3s_why::{reset_one, reset_why, why_one};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Our sending part of request stream `id` of `q` was reset: the client asked us to stop (RFC 9000 §3.5), or our HTTP/3 reset it,
/// for a reason in what it received, the GOAWAYs it sent and the responses refused (`quic::h3s_why::reset_why`).
pub open spec fn cut_off(q: SpecQuicServer, id: u64) -> bool {
    q.h3s.conn.streams.streams matches Some(s) && s.send_reset(id) && (s.reset_ours(id) ==> reset_why(
        s.rx_spec(id).events,
        quic::h3s_why::grounds(q.h3s.h3, q.h3s.refused),
        id,
        s.reset_code(id)->0,
    ))
}

/// Request stream `id` of `q`, which leads life `l`: if the bytes read there are owed a response, it is written, or the stream is cut
/// off, or an earlier answer waits to be sent.
pub open spec fn reply_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64) -> bool {
    owed_reply(h, cfg, l.acts, id) is Some ==> answered(h, cfg, l, l.acts, id) || cut_off(q, id) || !q.h3s.v_idle_spec()
}

/// `reply_kept` of every request stream.
#[verifier::opaque]
pub open spec fn replies_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    forall|id: u64| #[trigger] reply_kept(h, cfg, l, q, id)
}

/// Connection `c` at view `k`.
#[verifier::opaque]
pub open spec fn replies_at(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let w = led_of(run, units, k).0;
    &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
    &&& replies_kept(run[k].hist, cfg, w.ls[w.who[c]], run[k].slots[c].q)
}

/// Clause E2 of the answers, at every wait of the run (`story::accounted_by` has it).
#[verifier::opaque]
pub open spec fn replies_told(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c)
            && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open ==> replies_at(cfg, run, units, k, c)
}

/// Bytes that ask for no answer are owed none.
pub proof fn lemma_asks_none(cfg: SpecConfig, hd: Seq<u8>)
    ensures
        reply_to(cfg, hd) is Some ==> !asks_none(hd) && hd.len() > 0,
{
    lemma_reply_cases(cfg, hd);
    if hd.len() == 0 {
        reveal(h3::request::rfc_req);
        assert(h3::frame::rfc_frame_header(hd) is None);
        assert(rfc_request_stream(hd, false).0.len() == 0);
    }
}

/// Request `id` of an open connection, on whose stream HTTP/3 wrote something: that is the response owed there.
#[verifier::spinoff_prover]
proof fn lemma_reply_written(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        out_of(q).contains_key(id),
    ensures
        answered(h, cfg, l, l.acts, id),
{
    reveal(known);
    lemma_open_owed(h, cfg, l, q, id);
}

/// Request `id` of an open connection, on whose stream HTTP/3 wrote nothing and where it has no request to answer: the stream is cut off.
#[verifier::spinoff_prover]
proof fn lemma_reply_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        reply_to(cfg, read_bytes(h, l.acts, id)) is Some,
        !out_of(q).contains_key(id),
        !q.h3s.h3.v_req_answerable(id),
    ensures
        cut_off(q, id),
{
    assert(held(q) && q.h3s.v_heard(id) == read_bytes(h, l.acts, id)) by {
        reveal(known);
        lemma_open_heard(h, cfg, l, q, id);
    }
    lemma_asks_none(cfg, q.h3s.v_heard(id));
    lemma_out_of(q);
    assert(q.h3s.v_emitted(id).len() == 0);
    lemma_cut_off(q, id);
}

/// Request `id` of an open connection: what is owed there is written, or the stream is cut off, or the application has
/// the request still to answer.
pub proof fn lemma_reply_or_ask(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        owed_reply(h, cfg, l.acts, id) is Some,
    ensures
        answered(h, cfg, l, l.acts, id) || cut_off(q, id) || q.h3s.h3.v_req_answerable(id),
{
    if out_of(q).contains_key(id) {
        lemma_reply_written(h, cfg, l, q, id);
    } else if !q.h3s.h3.v_req_answerable(id) {
        lemma_reply_cut(h, cfg, l, q, id);
    }
}

pub proof fn lemma_reply_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        none_owed(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        reply_kept(h, cfg, l, q, id),
{
    if owed_reply(h, cfg, l.acts, id) is Some && q.h3s.v_idle_spec() {
        lemma_reply_or_ask(h, cfg, l, q, id);
        assert(!q.h3s.h3.v_closed()) by {
            reveal(known);
            reveal(held);
        }
    }
}

/// HTTP/3 heard a request (or what it answers itself) on stream `id` and wrote nothing there, and has no request there to answer.
proof fn lemma_cut_off(q: SpecQuicServer, id: u64)
    requires
        held(q),
        !q.h3s.h3.v_req_answerable(id),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        q.h3s.v_heard(id).len() > 0,
        !asks_none(q.h3s.v_heard(id)),
        q.h3s.v_emitted(id).len() == 0,
    ensures
        cut_off(q, id),
{
    let v = q.h3s;
    reveal(held);
    assert(quic::h3s_heard::heard_read(v, id)) by { reveal(quic::h3s_heard::h3s_heard_ok) }
    let s = v.conn.streams.streams->0;
    assert(not_left(v, s, id)) by { reveal(h3s_quits_ok) }
    assert(why_one(s, quic::h3s_why::grounds(v.h3, v.refused), id)) by { reveal(quic::h3s_why::h3s_why) }
}

proof fn lemma_none_left(s: SpecServer, c: ConnId)
    requires
        at_rest(s),
        s.slots.contains_key(c),
    ensures
        none_owed(s.slots[c].q),
{
}

proof fn lemma_replies_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
        none_owed(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        replies_kept(h, cfg, l, q),
{
    hide(none_owed);
    hide(reply_kept);
    reveal(replies_kept);
    assert forall|id: u64| #[trigger] reply_kept(h, cfg, l, q, id) by {
        lemma_reply_kept(h, cfg, l, q, id);
    }
}

pub proof fn lemma_replies_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        replies_at(cfg, run, units, k, c),
{
    hide(server_ok_run);
    hide(led_of);
    hide(at_rest);
    hide(none_owed);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_cfg_at(h, cfg, run, units, k);
    lemma_waited(h, cfg, run, units, k);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    lemma_none_left(s, c);
    lemma_replies_kept(s.hist, cfg, l, q);
    reveal(replies_at);
}

/// So at any clock read of a slot with no work left (`settled::slot_flushed`), of an open connection.
pub proof fn lemma_replies_flushed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        replies_at(cfg, run, units, k, c),
{
    hide(server_ok_run);
    hide(led_of);
    hide(none_owed);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_cfg_at(h, cfg, run, units, k);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(quic::h3_server_api::h3s_held_ok(q.h3s)) by {
        reveal(known);
        reveal(held);
    }
    assert(!crate::units::work_due(q)) by {
        reveal(crate::settled::slot_flushed);
    }
    crate::requests::lemma_none_owed(q);
    lemma_replies_kept(s.hist, cfg, l, q);
    reveal(replies_at);
}

pub proof fn lemma_replies_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        replies_told(cfg, run, units),
{
    hide(server_ok_run);
    reveal(replies_told);
    assert forall|k: int, c: ConnId|
        #![trigger units[k], run[k].slots.contains_key(c)]
        0 <= k < units.len() && slept_at(units, k) is Some && run[k].slots.contains_key(c)
            && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies replies_at(cfg, run, units, k, c) by {
        lemma_replies_at(h, cfg, run, units, k, c);
    }
}

} // verus!
