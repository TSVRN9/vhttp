//! A state in which the statement leaves the server nothing it may do (docs/areas, mastercheck): the client moved to an
//! address for which it left no connection ID.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient has no unused
//# connection IDs from the peer, it will not be able to send anything on
//# the new path until the peer provides one; see Section 9.5.
/// The client is on `y` under an ID of ours it used nowhere else, and gave us none to use there; its last address `x` still
/// has one.
pub open spec fn stranded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>) -> bool {
    &&& !ending(h, cfg, l, a)
    &&& forall|d: Seq<u8>| !#[trigger] cid_for(h, a, d, current_path(h, cfg, l, a))
    &&& validated(h, a, x) && !given_up(h, cfg, l, a, x) && cid_for(h, a, c, x)
}

/// Every packet to the client's address is refused, but one of closes.
pub proof fn lemma_no_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, now: u64, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    j: int, i: int)
    requires
        stranded(h, cfg, l, a, x, c),
        0 <= i < ps[j].frames.len(),
        !(ps[j].frames[i] is ConnectionClose),
    ensures
        !packet_allowed(h, cfg, l, a, now, current_path(h, cfg, l, a), ps, gens, j),
{
}

/// MM-60 (fixed), which was too strict: there the server was owed an acknowledgement or a probe, and could neither send, wait, drop
/// the connection nor close it. It may wait now, for a loss to declare or the idle timeout.
pub proof fn lemma_no_wait_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, t: int)
    requires
        stranded(h, cfg, l, a, x, c),
        due_at(h, cfg, l, a, t),
    ensures
        lost_at(h, cfg, l, a, t) || idle_at(h, cfg, l, a, true) == Some(t),
        !may_go(h, cfg, l, a) && !may_answer(h, cfg, l, a),
{
    assert(mute(h, cfg, l, a));
}

/// The server owes `y` an answer to challenge `x`.
pub open spec fn owes_answer(h: Seq<Ev>, a: Seq<Act>, x: Seq<u8>, y: Addr) -> bool {
    times_at(frames_out(h, a), SpecFrame::PathResponse(x), y) < times_at(frames_in(h, a), SpecFrame::PathChallenge(x), y)
}

/// `owes`, opaque.
#[verifier::opaque]
spec fn in_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    owes(h, cfg, l, a, until, d)
}

proof fn lemma_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        in_debt(h, cfg, l, a, until, d),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(in_debt);
}

proof fn lemma_echo_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Seq<u8>, y: Addr, until: Option<u64>)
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// MM-60's rest, without a move: the client probes from `y`, with no ID left for there. The answer may not go (it is no close,
/// `lemma_no_packet`'s reason), and the server may not wait. MM-63, where there is an ID: ours keeps four answers for an address
/// (`MAX_RESPONSES`), so after a fifth challenge in one turn it sleeps in this debt; quiche keeps a few too, but the RFC has no such
/// limit (§8.2.2).
pub proof fn lemma_no_wait_probed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Seq<u8>, y: Addr, until: Option<u64>)
    requires
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
        may_go(h, cfg, l, a),
        roomy(h, cfg, l, a, h.len(), y),
        owes_answer(h, a, x, y),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_echo_owed(h, cfg, l, a, x, y, until);
    lemma_debt(h, cfg, l, a, until, Duty::Echo(x, y));
}

/// No packet of that answer is allowed.
pub proof fn lemma_no_answer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, y: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        forall|d: Seq<u8>| !#[trigger] cid_for(h, a, d, y),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] is PathResponse,
    ensures
        !packet_allowed(h, cfg, l, a, now, y, ps, gens, j),
{
}

/// The finding of this file, for `account::lemma_account_findings`.
pub proof fn lemma_stuck_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, now: u64, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    until: Option<u64>)
{
    if stranded(h, cfg, l, a, x, c) {
        if 0 < ps.len() && 0 < ps[0].frames.len() && !(ps[0].frames[0] is ConnectionClose) {
            lemma_no_packet(h, cfg, l, a, x, c, now, ps, gens, 0, 0);
        }
    }
    if !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && may_go(h, cfg, l, a) && roomy(h, cfg, l, a, h.len(), x) && owes_answer(h, a, c, x) {
        lemma_no_wait_probed(h, cfg, l, a, c, x, until);
    }
    if (forall|d: Seq<u8>| !#[trigger] cid_for(h, a, d, x)) && 0 < ps.len() && 0 < ps[0].frames.len() && ps[0].frames[0] is PathResponse {
        lemma_no_answer(h, cfg, l, a, now, x, ps, gens, 0, 0);
    }
}

} // verus!
