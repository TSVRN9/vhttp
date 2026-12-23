//! What a server owes, one duty at a time (docs/areas, mastercheck). `master::owes` is a `match` over all of them, dear to open in a module
//! that brings in more of the statement; so it is opened here alone, behind `in_debt`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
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

} // verus!
