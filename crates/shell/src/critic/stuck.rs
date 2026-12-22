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

/// An ACK goes to no other address.
pub proof fn lemma_no_ack_elsewhere(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        ev_peer(h[at]) != current_path(h, cfg, l, a),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] is Ack,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        assert(probing(ps[j].frames));
    }
}

/// It may not wait past the time at which the packet that act `i` opened is to be acknowledged.
pub proof fn lemma_no_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, until: Option<u64>)
    requires
        !ending(h, cfg, l, a),
        0 <= i < a.len(),
        unacked(h, cfg, l, a, i),
        until matches Some(u) ==> u > time_of(h, a.take(i)) + cfg.params@.max_ack_delay * 1000,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let t = time_of(h, a.take(i)) + if a[i]->Opened_p.kind is OneRtt { cfg.params@.max_ack_delay * 1000 } else { 0 };
    assert(due_at(h, cfg, l, a, t));
}

/// Nor may it drop the connection before the idle timeout.
pub proof fn lemma_no_drop(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>)
    requires
        stranded(h, cfg, l, a, x, c),
        hs_complete(h, cfg, l, a),
        !spent(h, cfg, l, a),
        end_at(h, cfg, l, a, false) is None,
        idle_at(h, cfg, l, a, false) matches Some(t) ==> t > time_of(h, a),
    ensures
        !gone_ok(h, cfg, l, a),
{
    assert(validated(h, a, x) && !given_up(h, cfg, l, a, x) && cid_for(h, a, c, x));
}

/// Nor close it: no code is right.
pub proof fn lemma_no_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, code: u64)
    requires
        !closed_by_them(h, a),
        !broken(h, cfg, l, a, app, code),
        !may_close(h, cfg, l, a, app, code),
    ensures
        !close_ok(h, cfg, l, a, quic::payload::PacketKind::OneRtt, app, code),
{
}

/// The finding of this file, for `account::lemma_account_findings`.
pub proof fn lemma_stuck_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, now: u64, at: int, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>, i: int, until: Option<u64>)
{
    if stranded(h, cfg, l, a, x, c) {
        if 0 < ps.len() && 0 < ps[0].frames.len() && !(ps[0].frames[0] is ConnectionClose) {
            lemma_no_packet(h, cfg, l, a, x, c, now, ps, gens, 0, 0);
        }
        if ev_peer(h[at]) != current_path(h, cfg, l, a) && 0 < ps.len() && 0 < ps[0].frames.len() && ps[0].frames[0] is Ack {
            lemma_no_ack_elsewhere(h, cfg, l, a, at, ps, gens, 0, 0);
        }
        if 0 <= i < a.len() && unacked(h, cfg, l, a, i) && (until matches Some(u) ==> u > time_of(h, a.take(i)) + cfg.params@.max_ack_delay * 1000) {
            lemma_no_wait(h, cfg, l, a, i, until);
        }
        if hs_complete(h, cfg, l, a) && !spent(h, cfg, l, a) && end_at(h, cfg, l, a, false) is None && (idle_at(h, cfg, l, a, false) matches Some(t)
            ==> t > time_of(h, a)) {
            lemma_no_drop(h, cfg, l, a, x, c);
        }
        if !closed_by_them(h, a) && !broken(h, cfg, l, a, false, 0) && !may_close(h, cfg, l, a, false, 0) {
            lemma_no_close(h, cfg, l, a, false, 0);
        }
    }
}

} // verus!
