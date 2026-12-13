//! `H3ServerApi`'s composition (design §7.1, §9.10; SC-4, Task 23): the connection's steps (`conn_step_*`, `ConnApi`)
//! and h3's (`h3_step_*`, `H3Api`), in the order `H3ServerG` calls them, imply the glue's relations (`h3s_step_*`,
//! api_spec/h3s_compose.rs). A contract that does not compose fails here, before `H3ServerG`'s body (a fill) exists.
//!
//! Proved here: `on_datagram` and `on_timeout` (the connection's step, then `pump`), `transmit`, `receive` and `refeed`
//! (the connection's step alone), and `pump`'s loop step (each held event, fed to h3 through its `H3Api` call, meets
//! `one_call`; the events fold into `fed`).
//! Not stated here (fill H3-4, named): `pump`'s start, apply and flush, and through them `send_response` and
//! `shutdown`, compose h3's outputs with the glue's application of them (the `pending` queue, `stream_write` per
//! output, the write history `emitted`/`written`). No trait states that application yet; H3-4 writes it with
//! `H3ServerG`'s `apply`, and its composition lemma with it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_timeout, conn_step_poll_transmit};
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::api_spec::conn_vocab::trans::{lemma_crypto_kept_trans, lemma_keeps_later_timers};
#[allow(unused_imports)]
use crate::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use crate::api_spec::h3s_ensures::*;
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::pipe_step::{pipe_receive_step, refeed_step};
use crate::aead::SpecKeyPair;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
use crate::h3s_event::AppEvent;
use crate::recv_stream::SpecStreamEvent;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_step::{h3_step_on_stop_sending, h3_step_on_stream_data, h3_step_on_stream_reset};
use h3::conn::Output;

verus! {

// =====================================================================================================================
// pump's loop: one held event through h3
// =====================================================================================================================

/// The `H3Api` call `pump` makes for a held stream event, by its kind.
pub open spec fn h3_call_for(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o0: Seq<Output>, o1: Seq<Output>) -> bool {
    match e {
        SpecStreamEvent::Data { id, data, fin } => h3_step_on_stream_data(h0, h1, id, data, fin, o0, o1),
        SpecStreamEvent::Reset { id, code } => h3_step_on_stream_reset(h0, h1, id, code, o0, o1),
        SpecStreamEvent::StopSending { id, code } => h3_step_on_stop_sending(h0, h1, id, code, o0, o1),
    }
}

/// Each held event, fed through its `H3Api` call, meets the glue's `one_call` for it (`H3Server::pump`'s obligation
/// 1, 2b).
pub proof fn lemma_h3s_composes_event(h0: SpecH3, h1: SpecH3, e: SpecStreamEvent, o0: Seq<Output>, o1: Seq<Output>)
    requires
        h3_call_for(h0, h1, e, o0, o1),
    ensures
        v_one_call(h0, h1, e, o0, o1),
{
}

/// `pump`'s loop step: the events fed so far, then one more meeting `one_call`, are `fed`.
pub proof fn lemma_h3s_fed_push(
    h0: SpecH3,
    evs: Seq<SpecStreamEvent>,
    hm: SpecH3,
    e: SpecStreamEvent,
    h1: SpecH3,
    o0: Seq<Output>,
    o1: Seq<Output>,
)
    requires
        v_fed(h0, evs, hm),
        v_one_call(hm, h1, e, o0, o1),
    ensures
        v_fed(h0, evs.push(e), h1),
{
    assert(evs.push(e).drop_last() =~= evs);
    assert(evs.push(e).last() == e);
}

/// `pump`'s loop start: no event fed leaves h3 as it was.
pub proof fn lemma_h3s_fed_empty(h0: SpecH3)
    ensures
        v_fed(h0, Seq::empty(), h0),
{
}

// =====================================================================================================================
// The glue's relations from the connection's steps
// =====================================================================================================================

/// `transmit`: `ConnApi::poll_transmit`, nothing else moves.
pub proof fn lemma_h3s_composes_transmit(old: SpecH3Server, new: SpecH3Server, now: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(old.conn, new.conn, now, r),
        h3s_conn_only(old, new),
    ensures
        h3s_step_transmit(old, new, now, r),
{
    reveal(h3s_step_transmit);
}

/// `receive`: `pipeline::receive` on the connection (the pipeline's relation over `ConnApi`'s steps, pipe_step.rs),
/// nothing else moves.
pub proof fn lemma_h3s_composes_receive(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
)
    requires
        pipe_receive_step(old.conn, keys, d, path, now, rand, new.conn),
        h3s_conn_only(old, new),
    ensures
        h3s_step_receive(old, keys, d, path, now, rand, new),
{
    reveal(h3s_step_receive);
}

/// `refeed`: `pipeline::refeed_one_rtt` on the connection, nothing else moves.
pub proof fn lemma_h3s_composes_refeed(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
)
    requires
        refeed_step(old.conn, keys, d, path, now, rand, new.conn),
        h3s_conn_only(old, new),
    ensures
        h3s_step_refeed(old, keys, d, path, now, rand, new),
{
    reveal(h3s_step_refeed);
}

/// `on_datagram`: `ConnApi::on_datagram` on the opened packets (only the connection moves), then `pump`. The glue's
/// own clauses follow: no datagram goes out (both steps keep `out_log`), nothing is left for h3 once started, and the
/// events only grow (`pump`'s).
pub proof fn lemma_h3s_composes_on_datagram(
    old: SpecH3Server,
    m: SpecH3Server,
    new: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
)
    requires
        conn_step_on_datagram(old.conn, m.conn, path, datagram_len, packets, error, now, rand),
        h3s_conn_only(old, m),
        h3s_step_pump(m, new, a0, a1),
    ensures
        h3s_step_on_datagram(old, new, path, datagram_len, packets, error, now, rand, a0, a1),
{
    reveal(h3s_step_pump);
    assert(h3s_on_datagram_mid(old, m, new, path, datagram_len, packets, error, now, rand, a0, a1));
    reveal(h3s_step_on_datagram);
}

/// `on_timeout`: `ConnApi::on_timeout` (only the connection moves), then `pump`. The glue's clauses follow from the
/// connection's: `pump` keeps the timers it found later than `now` (`keeps_later`), does not move the clock back,
/// keeps the CRYPTO state and the drained levels.
pub proof fn lemma_h3s_composes_on_timeout(
    old: SpecH3Server,
    m: SpecH3Server,
    new: SpecH3Server,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
)
    requires
        conn_step_on_timeout(old.conn, m.conn, now, rand),
        h3s_conn_only(old, m),
        h3s_step_pump(m, new, a0, a1),
    ensures
        h3s_step_on_timeout(old, new, now, rand, a0, a1),
{
    reveal(h3s_step_pump);
    lemma_keeps_later_timers(new.conn, m.conn, now);
    lemma_crypto_kept_trans(new.conn, m.conn, old.conn);
    assert(v_drained_kept(new.v_conn_spec(), old.v_conn_spec())) by {
        assert forall|k: crate::payload::PacketKind| #[trigger] v_crypto_drained(old.conn, k) implies v_crypto_drained(
            new.conn,
            k,
        ) by {
            assert(v_crypto_drained(m.conn, k));
        }
    }
    assert(h3s_ensures_on_timeout(old, new, now, rand, a0, a1));
    reveal(h3s_step_on_timeout);
}

} // verus!

verus! {

// =====================================================================================================================
// Cost and memory: the glue's constants cover the calls it makes (RCA C23; Task 23, rulings (b)/(c))
// =====================================================================================================================

/// The calls one glue call may make (the envelope `H3ServerG`'s fill stays within): at most `H3S_CALLS` connection
/// and h3 calls, on at most `H3S_BYTES · (d + 1)` units in all, for a glue call on `d` units. 12 (ruling H34-R1, R7):
/// per held event one h3 call, at most `MAX_OUTS` (6) connection calls, and the `tracked` check and `stream_release`
/// (9 calls), with headroom.
pub const H3S_CALLS: u64 = 12;

pub const H3S_BYTES: u64 = 2;

/// Each glue constant covers its callees' at the envelope: per unit of input, per call, per tree level (the h3 calls
/// run on the glue's state, so their `n` is the glue's).
pub proof fn lemma_h3s_cost_covers()
    ensures
        H3S_BYTES * (crate::api::cost::c_conn_byte() + h3::api::c_h3_byte()) <= crate::h3_server_api::c_h3s_byte(),
        H3S_CALLS * (crate::api::cost::c_conn_call() + crate::api::cost::c_conn_byte() + h3::api::c_h3_unit()
            + h3::api::c_h3_byte()) <= crate::h3_server_api::c_h3s_unit(),
        H3S_CALLS * h3::api::c_h3_level() <= crate::h3_server_api::c_h3s_level(),
{
    crate::api::cost::lemma_conn_cost_values();
    h3::api::lemma_h3_cost_values();
    crate::h3_server_api::lemma_h3s_cost_values();
}

/// T7 bottom-up: the glue's cap holds the connection's, h3's and its own (the pending queue's entries and the write
/// history, 1 MiB); h3's cap holds the stream buffers the transport admits: every request stream's at `2 ·
/// REQ_BUF_CAP` and every peer uni stream's at `2 · UNI_BUF_CAP` (BQF's fixed buffers, made at creation), at most
/// `MAX_LOCAL_STREAMS` of each (our `initial_max_streams_*`, `local_tp_ok`), and 1 MiB for its tables; and the held
/// request heads (C34, ruling REQ2-R2: at most `H3_MAX_PEER_STREAMS`, `held_max`).
pub proof fn lemma_h3s_mem_parts()
    ensures
        crate::api::cost::conn_mem_cap() + h3::api::mem_h3() + 0x10_0000 + crate::h3s_held::held_max()
            <= crate::h3_server_api::mem_h3s(),
        (crate::streams::MAX_LOCAL_STREAMS as nat) * (2 * (h3::request::REQ_BUF_CAP as nat) + 2 * (
        h3::uni::UNI_BUF_CAP as nat)) + 0x10_0000 <= h3::api::mem_h3(),
{
    crate::api::cost::lemma_conn_cost_values();
    h3::api::lemma_h3_cost_values();
    crate::h3_server_api::lemma_h3s_cost_values();
    crate::h3s_held::lemma_held_values();
}

/// h3's stream-count requires (`H3Api::on_stream_data`, ruling G1) names the transport's limit: the peer streams of
/// each type our transport parameters and MAX_STREAMS credit allow (`initial_max_streams_bidi`/`_uni` <=
/// `MAX_LOCAL_STREAMS`, `local_tp_ok`; RFC 9000 §4.6).
pub proof fn lemma_h3_peer_streams()
    ensures
        crate::streams::MAX_LOCAL_STREAMS == h3::limits::H3_MAX_PEER_STREAMS,
{
}

} // verus!
