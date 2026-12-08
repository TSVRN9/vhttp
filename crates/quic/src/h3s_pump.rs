//! `H3ServerG`'s pump layer (H34F4): what a run of connection calls keeps, as one transitive relation. `pump_kept(c1, c0)`
//! is the connection part of `h3s_ensures_pump` (timers, CRYPTO, phase, liveness, the output log, recovery's presence)
//! that every connection op `pump` makes states, and `lemma_pump_kept_*` is each op's step into it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::*;
#[cfg(verus_keep_ghost)]
use crate::conn::conn_rec_kept;
use crate::payload::PacketKind;
use crate::recv_stream::StreamEvent;

verus! {

pub open spec fn pump_kept(c1: SpecConn, c0: SpecConn) -> bool {
    &&& c1.v_keeps_later(c0)
    &&& c1.v_out_log() == c0.v_out_log()
    &&& (c1.rs is Some) == (c0.rs is Some)
}

pub proof fn lemma_pump_kept_refl(c: SpecConn)
    ensures
        pump_kept(c, c),
{
    lemma_keeps_later_refl(c);
}

pub proof fn lemma_pump_kept_trans(c2: SpecConn, c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c2, c1),
        pump_kept(c1, c0),
    ensures
        pump_kept(c2, c0),
{
    lemma_keeps_later_trans(c2, c1, c0);
}

/// What `pump_kept` gives of `h3s_ensures_pump`'s connection clauses.
pub proof fn lemma_pump_kept_ensures(c1: SpecConn, c0: SpecConn)
    requires
        pump_kept(c1, c0),
    ensures
        c1.v_keeps_later(c0),
        c1.v_crypto_kept(c0),
        v_drained_kept(c1, c0),
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        c1.v_live(PacketKind::OneRtt) == c0.v_live(PacketKind::OneRtt),
        c1.v_out_log() == c0.v_out_log(),
        (c1.rs is Some) == (c0.rs is Some),
{
    lemma_keeps_later_crypto_kept(c1, c0);
    lemma_keeps_later_live_drained(c1, c0);
}

pub proof fn lemma_pump_kept_write(c0: SpecConn, c1: SpecConn, id: u64, d: Seq<u8>, fin: bool, r: Result<usize, ()>)
    requires
        conn_step_stream_write(c0, c1, id, d, fin, r),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_reset(c0: SpecConn, c1: SpecConn, id: u64, code: u64)
    requires
        conn_step_stream_reset(c0, c1, id, code),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_stop(c0: SpecConn, c1: SpecConn, id: u64, code: u64)
    requires
        conn_step_stream_stop_sending(c0, c1, id, code),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_release(c0: SpecConn, c1: SpecConn, id: u64)
    requires
        conn_step_stream_release(c0, c1, id),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_close(c0: SpecConn, c1: SpecConn, code: u64, app: bool, reason: Seq<u8>, now: u64)
    requires
        conn_step_close(c0, c1, code, app, reason, now),
    ensures
        pump_kept(c1, c0),
        c1.v_events_spec() == c0.v_events_spec(),
{
    reveal(conn_rec_kept);
    assert(c1.v_keeps_later(c0));
    assert(c1.v_out_log() == c0.v_out_log());
    assert((c1.rs is Some) == (c0.rs is Some));
}

pub proof fn lemma_pump_kept_poll(c0: SpecConn, c1: SpecConn, o0: Seq<StreamEvent>, o1: Seq<StreamEvent>)
    requires
        conn_step_poll_stream_events(c0, c1, o0, o1),
    ensures
        pump_kept(c1, c0),
{
    reveal(conn_rec_kept);
}

} // verus!
