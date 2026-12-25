//! The connection's own record of the packets processed (`rx_log`) says when each was: at the time of the call that brought it, for the
//! connection's clock is never ahead of its caller's. The delay an ACK frame names counts from there (RFC 9000 §13.2.5; `frame_told`).
use super::conn_on::*;
use super::conn_step::*;
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::*;
use super::p4d_pipe::*;
use super::pipe_step::*;
use crate::protect::SpecRx;
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::*;
use vstd::prelude::*;

verus! {

/// From `a` to `b` by a call at `t`: each packet processed is logged at `t`.
#[verifier::opaque]
pub open spec fn stamped(a: SpecConn, b: SpecConn, t: u64) -> bool {
    &&& a.rx_log.len() <= b.rx_log.len() && b.rx_log.take(a.rx_log.len() as int) == a.rx_log
    &&& !(a.v_phase_spec() is Open) ==> b.rx_log == a.rx_log
    &&& a.v_phase_spec() is Open && a.now <= t ==> forall|k: int| a.rx_log.len() <= k < b.rx_log.len() ==> (#[trigger] b.rx_log[k]).now == t
}

/// A call that processes nothing.
pub proof fn lemma_stamp_same(a: SpecConn, b: SpecConn, t: u64)
    requires
        b.rx_log == a.rx_log,
    ensures
        stamped(a, b, t),
{
    reveal(stamped);
    assert(a.rx_log.take(a.rx_log.len() as int) =~= a.rx_log);
}

pub proof fn lemma_stamp_trans(a: SpecConn, b: SpecConn, c: SpecConn, t: u64)
    requires
        stamped(a, b, t),
        timed_to(a, b, t),
        stamped(b, c, t),
    ensures
        stamped(a, c, t),
{
    reveal(stamped);
    let (x, y, z) = (a.rx_log, b.rx_log, c.rx_log);
    assert(z.take(x.len() as int) =~= z.take(y.len() as int).take(x.len() as int));
    assert forall|k: int| 0 <= k < y.len() implies #[trigger] z[k] == y[k] by {
        assert(z.take(y.len() as int)[k] == z[k]);
    }
}

pub proof fn lemma_stamp_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        stamped(a, b, now),
{
    let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] b.v_dgram_in(a, packets, took, error)
        && conn_took_logged(a, b, path, len, now, packets, error, took);
    lemma_took_rx(a, b, path, len, now, packets, error, took);
    lemma_unfold_v_now_spec(a);
    reveal(stamped);
}

/// The whole of a received datagram's work (`pipeline::receive`).
pub proof fn lemma_stamp_pipe(a: SpecConn, rx: SpecRx, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, c: SpecConn)
    requires
        pipe_receive_rx(a, rx, d, path, now, rand, c),
    ensures
        stamped(a, c, now),
{
    let b = choose|b: SpecConn| #[trigger] pipe_mid(a, rx, d, path, now, rand, b, c);
    lemma_stamp_datagram(a, b, path, d.len() as usize, rx.packets, rx.error, now, rand);
    if rx.reset_tail is Some {
        assert(c.rx_log =~= b.rx_log);
        reveal(stamped);
    }
}

/// A packet logged at another time is refused.
pub proof fn lemma_misstamped_rejects(a: SpecConn, b: SpecConn, t: u64, k: int)
    requires
        a.v_phase_spec() is Open,
        a.now <= t,
        a.rx_log.len() <= k < b.rx_log.len(),
        b.rx_log[k].now != t,
    ensures
        !stamped(a, b, t),
{
    reveal(stamped);
}

} // verus!
