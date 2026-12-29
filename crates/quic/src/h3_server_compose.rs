//! `H3ServerApi`'s composition (design §7.1, §9.10; SC-4, Task 23): the connection's steps (`conn_step_*`, `ConnApi`)
//! and h3's (`h3_step_*`, `H3Api`), in the order `H3ServerG` calls them, imply the glue's relations (`h3s_step_*`,
//! api_spec/h3s_compose.rs). `H3ServerG`'s bodies call these (h3s_rx.rs, h3s_drive.rs, h3s_pump.rs).
//!
//! Proved here: `on_datagram` and `on_timeout` (the connection's step, then `pump`), `transmit`, `receive` and `refeed`
//! (the connection's step alone), and `pump`'s loop step (the events, each meeting `one_call`, fold into `fed`).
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
use h3::conn::Output;

verus! {

// =====================================================================================================================
// pump's loop: one held event through h3
// =====================================================================================================================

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

/// Nothing fed, nothing emitted.
pub proof fn lemma_h3s_fed_em_none(h: SpecH3, m: spec_fn(u64) -> Seq<u8>)
    ensures
        h3s_fed_em(h, m, Seq::empty(), h, m),
{
    reveal(h3s_fed_em);
}

/// `lemma_h3s_fed_push`, with what h3 emitted.
pub proof fn lemma_h3s_fed_em_push(
    h0: SpecH3,
    m0: spec_fn(u64) -> Seq<u8>,
    evs: Seq<SpecStreamEvent>,
    hm: SpecH3,
    mm: spec_fn(u64) -> Seq<u8>,
    e: SpecStreamEvent,
    h1: SpecH3,
    m1: spec_fn(u64) -> Seq<u8>,
    o0: Seq<Output>,
    o1: Seq<Output>,
)
    requires
        h3s_fed_em(h0, m0, evs, hm, mm),
        v_one_call(hm, h1, e, o0, o1),
        h3s_em_step(mm, h3::conn::added(o0, o1), m1),
    ensures
        h3s_fed_em(h0, m0, evs.push(e), h1, m1),
{
    reveal(h3s_fed_em);
    assert(evs.push(e).drop_last() =~= evs);
    assert(evs.push(e).last() == e);
}

// =====================================================================================================================
// The glue's relations from the connection's steps
// =====================================================================================================================

/// `transmit`: `ConnApi::poll_transmit`, nothing else moves.
pub proof fn lemma_h3s_composes_transmit(old: SpecH3Server, new: SpecH3Server, now: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(old.conn, new.conn, now, r),
        h3s_conn_only(old, new),
        crate::h3s_rejects::rejects_held(old.conn, old.emitted),
        !crate::conn::v_has_records(old.conn) ==> !crate::conn::v_has_records(new.conn),
    ensures
        h3s_step_transmit(old, new, now, r),
{
    reveal(h3s_step_transmit);
    if let Some(d) = r {
        crate::h3s_rejects::lemma_unsaid_sent(old.conn, new.conn, now, d, old.emitted);
    }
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

/// T7 bottom-up: the glue's cap holds the connection's, h3's and its own (the pending queue's bytes, `H3S_PENDING_BYTES`, its slots
/// and the glue's fields, `h3s_fixed`); h3's cap
/// holds its stream tables full (`h3_conn_parts`: `H3_MAX_PEER_STREAMS` request and `H3_MAX_PEER_UNI` uni streams); and the held
/// request heads (C34, ruling REQ2-R2: at most `H3_MAX_PEER_STREAMS`, `held_max`). The connection's cap covers
/// recovery's.
pub proof fn lemma_h3s_mem_parts()
    ensures
        crate::api::cost::conn_mem_cap() + h3::api::mem_h3() + crate::h3_server_api::H3S_PENDING_BYTES as nat + crate::h3s_held::held_max()
            + crate::h3s_glue::h3s_fixed() <= crate::h3_server_api::mem_h3s(),
        h3::conn::h3_conn_parts() <= h3::api::mem_h3(),
        crate::api::cost::rec_mem_cap() <= crate::api::cost::conn_mem_cap(),
{
    crate::api::cost::lemma_rec_mem_within_conn();
    h3::conn::lemma_h3_conn_parts();
    crate::api::cost::lemma_conn_cost_values();
    h3::api::lemma_h3_cost_values();
    crate::h3_server_api::lemma_h3s_cost_values();
    crate::h3s_held::lemma_held_values();
}

/// h3's stream-count requires (`H3Api::on_stream_data`, ruling G1) names the transport's limit: the peer streams of
/// each type our transport parameters and MAX_STREAMS credit allow (`initial_max_streams_bidi`/`_uni` <=
/// `MAX_LOCAL_STREAMS`/`MAX_LOCAL_UNI`, `local_tp_ok`; RFC 9000 §4.6).
pub proof fn lemma_h3_peer_streams()
    ensures
        crate::streams::MAX_LOCAL_STREAMS == h3::limits::H3_MAX_PEER_STREAMS,
        crate::streams::MAX_LOCAL_UNI == h3::limits::H3_MAX_PEER_UNI,
{
}

} // verus!
