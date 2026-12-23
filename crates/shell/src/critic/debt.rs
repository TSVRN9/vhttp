//! What a server owes, one duty at a time (docs/areas, mastercheck). `master::owes` is a `match` over all of them, dear to open in a module
//! that brings in more of the statement; so it is opened here alone, behind `in_debt`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// `owes`, opaque.
#[verifier::opaque]
pub open spec fn in_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    owes(h, cfg, l, a, until, d)
}

pub proof fn lemma_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        in_debt(h, cfg, l, a, until, d),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(in_debt);
}

/// A reset the client is owed is a debt.
pub proof fn lemma_reset_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
        may_go(h, cfg, l, a),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Reset(id)),
{
    reveal(in_debt);
}

/// A response still to be written is a debt.
pub proof fn lemma_reply_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id) && !clogged(h, l, a),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(in_debt);
}

/// So is our control stream, once the handshake is complete.
pub proof fn lemma_control_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Control),
{
    reveal(in_debt);
}

/// To wake by a time it must act at.
pub proof fn lemma_wake_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, t: int)
    requires
        due_at(h, cfg, l, a, t),
        until matches Some(u) ==> u > t,
    ensures
        in_debt(h, cfg, l, a, until, Duty::Wake(t)),
{
    reveal(in_debt);
}

/// A close.
pub proof fn lemma_close_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a),
        may_answer(h, cfg, l, a),
        closed_by_us(h, a) is None,
    ensures
        in_debt(h, cfg, l, a, until, Duty::Close),
{
    reveal(in_debt);
}

/// A probe.
pub proof fn lemma_probe_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        may_answer(h, cfg, l, a),
        !discarded(h, cfg, l, a, k),
        owes_probe(a, k),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Probe(k)),
{
    reveal(in_debt);
}

/// The server owes `y` an answer to challenge `x`.
pub open spec fn owes_answer(h: Seq<Ev>, a: Seq<Act>, x: Seq<u8>, y: Addr) -> bool {
    times_at(frames_out(h, a), SpecFrame::PathResponse(x), y) < times_at(frames_in(h, a), SpecFrame::PathChallenge(x), y)
}

/// The answer to a challenge is a debt.
pub proof fn lemma_echo_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Seq<u8>, y: Addr, until: Option<u64>)
    requires
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
        may_go(h, cfg, l, a),
        roomy(h, cfg, l, a, h.len(), y),
        owes_answer(h, a, x, y),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Echo(x, y)),
{
    reveal(in_debt);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Cancellation of stream transmission, as carried in a RESET_STREAM
//# frame, is sent until acknowledged or until all stream data is
//# acknowledged by the peer (that is, either the "Reset Recvd" or
//# "Data Recvd" state is reached on the sending part of the stream).
/// MM-87: the server resets request `id` for a reason of its own (it takes no more requests, or the header section is too large), and
/// every packet with the reset is lost. Nothing is owed for the stream any more, so the client may wait for ever.
pub proof fn lemma_lost_reset_forgotten(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, o: nat)
    requires
        reset_by(frames_out(h, a), id),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
        !stopped_by(frames_in(h, a), id),
        !reset_by(frames_in(h, a), id),
        !(rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_))),
    ensures
        !in_debt(h, cfg, l, a, until, Duty::Reply(id)),
        !in_debt(h, cfg, l, a, until, Duty::Stream(id, o)),
        !in_debt(h, cfg, l, a, until, Duty::Reset(id)),
{
    reveal(in_debt);
    let g = frames_in(h, a);
    assert forall|c: u64| #[trigger] times_in(g, SpecFrame::StopSending { stream_id: id, error_code: c }) == 0 by {
        lemma_never_in(g, id, c);
    }
}

/// A STOP_SENDING of stream `id` that is not in `g` at all is in it no times.
proof fn lemma_never_in(g: Seq<Fr>, id: u64, c: u64)
    requires
        !stopped_by(g, id),
    ensures
        times_in(g, SpecFrame::StopSending { stream_id: id, error_code: c }) == 0,
    decreases g.len(),
{
    if g.len() > 0 {
        assert forall|i: int| 0 <= i < g.drop_last().len() implies !((#[trigger] g.drop_last()[i]).f matches SpecFrame::StopSending { stream_id, .. }
            && stream_id == id) by {
            assert(g.drop_last()[i] == g[i]);
        }
        lemma_never_in(g.drop_last(), id, c);
        assert(g.last() == g[g.len() - 1]);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Similarly, a request to cancel stream transmission, as encoded in
//# a STOP_SENDING frame, is sent until the receiving part of the
//# stream enters either a "Data Recvd" or "Reset Recvd" state; see
//# Section 3.5.
/// MM-87, the other half: a STOP_SENDING sent once, lost or not, ends what is owed for reading the stream, and no `Duty` is about one.
pub proof fn lemma_lost_stop_forgotten(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        stopped_by(frames_out(h, a), id),
    ensures
        !in_debt(h, cfg, l, a, until, Duty::Read(id, n)),
        !in_debt(h, cfg, l, a, until, Duty::Fin(id)),
{
    reveal(in_debt);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A sender SHOULD avoid retransmitting information from packets once
//# they are acknowledged.  This includes packets that are acknowledged
//# after being declared lost, which can happen in the presence of
//# network reordering.
/// MM-88, too strict: the packet with our HANDSHAKE_DONE was declared lost, and then the client acknowledged it. The server owes the
/// frame again all the same; so for every frame `carried_by` is asked about.
pub proof fn lemma_acknowledged_is_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        may_go(h, cfg, l, a),
        hs_complete(h, cfg, l, a),
        0 <= n < frames_out(h, a).len() && frames_out(h, a)[n].f is HandshakeDone,
        ack_got(h, a, frames_out(h, a)[n].k, frames_out(h, a)[n].pn),
        forall|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is HandshakeDone ==> is_lost(
            a,
            frames_out(h, a)[i].k,
            frames_out(h, a)[i].pn,
        ),
    ensures
        in_debt(h, cfg, l, a, until, Duty::Done),
{
    reveal(in_debt);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
/// MM-90: act `m` took the connection from `y` to where it is now, and the server has sent `y` no challenge since. Once the new address is
/// validated it owes none: an attacker who sends the client's packets on from elsewhere, first, has the connection.
pub proof fn lemma_left_path_unasked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, m: int, y: Addr)
    requires
        0 <= m < a.len(),
        current_path(h, cfg, l, a.take(m)) == y,
        current_path(h, cfg, l, a.take(m + 1)) != y,
        current_path(h, cfg, l, a) == current_path(h, cfg, l, a.take(m + 1)),
        validated(h, a, current_path(h, cfg, l, a)),
        forall|n: int, b: bool| m <= n < a.len() ==> !#[trigger] challenged(h, a, n, y, b),
    ensures
        !in_debt(h, cfg, l, a, until, Duty::Challenge),
{
    reveal(in_debt);
}

} // verus!
