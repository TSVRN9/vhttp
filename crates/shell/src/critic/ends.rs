//! Clients that lose the server, by a new address or by a close they cannot read (docs/areas, mastercheck): RFC 9000 §9 and
//! §10.2.3.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9
//# An endpoint MUST
//# perform path validation (Section 8.2) if it detects any change to a
//# peer's address, unless it has previously validated that address.
/// MM-80: no datagram from an address new to a connection need be taken up, whatever it holds and however often it comes. So a
/// client whose NAT gives it another port has lost its connection, though it may migrate and its packets open.
pub proof fn lemma_move_ignored(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int, a: Seq<Act>| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], tick_of(h, at)) == Some(a) ==> !#[trigger] known_addr(h, a, ev_peer(h[at])),
        forall|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 ==> born(#[trigger] ls[j]) != at,
        !names_none(h, cfg, ls, at) && !opens_conn(h, cfg, ls, at),
    ensures
        received_ok(h, cfg, ls, at),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Under these
//# circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
//# both Handshake and Initial packets to ensure that at least one of
//# them is processable by the client.
/// MM-81: a close in one packet, of any kind, is all that is owed. In a Handshake packet to a client that never got our Initial, and
/// so has no Handshake keys, it tells nothing.
pub proof fn lemma_close_unreadable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecOutPacket, gens: Seq<nat>, until: Option<u64>)
    requires
        p.kind is Handshake,
        p.frames.len() == 1 && p.frames[0] is ConnectionClose,
    ensures
        !owes(h, cfg, l, a.push(Act::Sent { at, ps: Seq::empty().push(p), gens }), until, Duty::Close),
{
    let ps = Seq::<SpecOutPacket>::empty().push(p);
    let b = a.push(Act::Sent { at, ps, gens });
    assert(b.drop_last() =~= a);
    assert(ps.drop_last() =~= Seq::<SpecOutPacket>::empty());
    let fs = frames_of(0, arbitrary(), ps);
    assert(frames_of(0, arbitrary(), ps.drop_last()).len() == 0);
    assert(fs.len() == 1 && fs.last().f == p.frames[0]);
    assert(last_close(fs) is Some);
    assert(closed_by_us(h, b) is Some);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# To minimize the state that an endpoint
//# maintains for a closing connection, endpoints MAY send the exact same
//# packet in response to any received packet.
/// MM-83, too strict: a server that keeps only the bytes of its close may not send them again, as their packet number was used.
pub proof fn lemma_same_close_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, p: SpecOutPacket, g: nat, i: int)
    requires
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].k == p.kind && pkts(h, a)[i].pn == p.pn,
        p.frames.len() == 1 && p.frames[0] is ConnectionClose,
    ensures
        !packet_allowed(h, cfg, l, a, now, to, Seq::empty().push(p), Seq::empty().push(g), 0),
{
    let ps = Seq::<SpecOutPacket>::empty().push(p);
    assert(ps[0] == p);
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_end_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecOutPacket)
{
    let ls = Seq::empty().push(l);
    if until_tick(l, tick_of(h, at)) is Some && !known_addr(h, until_tick(l, tick_of(h, at))->0, ev_peer(h[at])) && born(l) != at && !names_none(h, cfg, ls, at)
        && !opens_conn(h, cfg, ls, at) {
        lemma_move_ignored(h, cfg, ls, at);
    }
    if p.kind is Handshake && p.frames.len() == 1 && p.frames[0] is ConnectionClose {
        lemma_close_unreadable(h, cfg, l, a, at, p, Seq::empty().push(0), None);
    }
    if 0 <= at < pkts(h, a).len() && pkts(h, a)[at].k == p.kind && pkts(h, a)[at].pn == p.pn && p.frames.len() == 1 && p.frames[0] is ConnectionClose {
        lemma_same_close_refused(h, cfg, l, a, 0, arbitrary(), p, 0, at);
    }
}

} // verus!
