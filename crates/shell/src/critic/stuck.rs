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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// MM-60's rest (fixed), which was too strict: the client probes from `y`, with no ID left for there. The answer may not go (it is no
/// close, `lemma_no_packet`'s reason), and it is not owed.
pub proof fn lemma_no_wait_probed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, ev_peer(h[a[n]->Opened_at])),
    ensures
        !owes(h, cfg, l, a, until, Duty::Echo(n, x)),
{
    crate::critic::debt::lemma_echo_not_owed(h, cfg, l, a, n, x, until);
    reveal(crate::critic::debt::owing);
}

/// A challenge from an address the server can reach is owed its answer (§8.2.2).
pub proof fn lemma_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        owes_echo(h, a, n, x),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_echo_owed(h, cfg, l, a, n, x, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Echo(n, x));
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
pub proof fn lemma_stuck_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, now: u64, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
{
    if stranded(h, cfg, l, a, x, c) {
        if 0 < ps.len() && 0 < ps[0].frames.len() && !(ps[0].frames[0] is ConnectionClose) {
            lemma_no_packet(h, cfg, l, a, x, c, now, ps, gens, 0, 0);
        }
    }
    if (forall|d: Seq<u8>| !#[trigger] cid_for(h, a, d, x)) && 0 < ps.len() && 0 < ps[0].frames.len() && ps[0].frames[0] is PathResponse {
        lemma_no_answer(h, cfg, l, a, now, x, ps, gens, 0, 0);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// MM-101 (fixed), which was too strict: the server had to wake for an acknowledgement that the amplification limit lets it not send, so
/// one that kept to the limit could not sleep. With nothing else to wait for, it owes no waking now.
pub proof fn lemma_ack_held_back_unowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        !ending(h, cfg, l, a),
        !roomy(h, cfg, l, a, h.len(), current_path(h, cfg, l, a)),
        !lost_at(h, cfg, l, a, t),
        idle_at(h, cfg, l, a, true) != Some(t),
    ensures
        !due_at(h, cfg, l, a, t),
{
    assert(!validated(h, a, current_path(h, cfg, l, a)));
}

} // verus!
