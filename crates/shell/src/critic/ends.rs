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
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9
//# An endpoint MUST
//# perform path validation (Section 8.2) if it detects any change to a
//# peer's address, unless it has previously validated that address.
/// MM-80 (fixed): a datagram from an address new to connection `j`, which keeps fewer than it may, sent to the address of the server's that
/// the connection began at, is not taken up: a client whose NAT
/// gives it another port had lost its connection.
pub proof fn lemma_move_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, a: Seq<Act>)
    requires
        0 <= j < ls.len() && until_tick(ls[j], tick_of(h, at)) == Some(a),
        !gone_by(ls[j], at),
        addrs(h, a).len() < quic::path::MAX_PATHS && at_home(h, a, ev_peer(h[at])),
        !all_opened(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at),
        !ends_in_ended_token(h, cfg, ls, at),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Under these
//# circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
//# both Handshake and Initial packets to ensure that at least one of
//# them is processable by the client.
/// MM-81 (fixed): `b` ends with a close in packets of kind `k` alone, a Handshake packet say, to a client that has no keys for it; it is
/// still owed in `q`, an Initial packet.
pub proof fn lemma_close_unreadable_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, q: PacketKind, until: Option<u64>)
    requires
        !(end_at(h, cfg, l, b, false) matches Some(t) && t <= time_of(h, b)),
        must_close(h, cfg, l, b),
        !closed_by_them(h, b) && !spent(h, cfg, l, b) && may_answer(h, cfg, l, b),
        q is Initial && !close_in(b, q),
        keys_of(h, cfg, l, b, q, 0) is Some && !space_done(h, cfg, l, b, q),
    ensures
        !asleep_ok(h, cfg, l, b, until),
{
    crate::critic::debt::lemma_close_debt(h, cfg, l, b, until, q);
    crate::critic::debt::lemma_debt(h, cfg, l, b, until, Duty::Close(q));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Under these
//# circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
//# both Handshake and Initial packets to ensure that at least one of
//# them is processable by the client.
/// The near case of the clause `hs_offered`: act `i` sent the ServerHello (CRYPTO bytes in an Initial packet, TLS having written its Handshake flight), so
/// the client may have those keys, and a server that closes in Initial packets alone is refused.
pub proof fn lemma_close_initial_alone_after_hello_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int, j: int, m: int)
    requires
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len(),
        a[i]->Sent_ps[j].kind is Initial && 0 <= m < a[i]->Sent_ps[j].frames.len() && a[i]->Sent_ps[j].frames[m] is Crypto,
        tls_messages(tls(h, cfg, l, a.take(i)).1, Level::Handshake).len() > 0,
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        !close_in(a, PacketKind::Handshake),
        keys_of(h, cfg, l, a, PacketKind::Handshake, 0) is Some && !space_done(h, cfg, l, a, PacketKind::Handshake),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(hs_offered(h, cfg, l, a));
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, PacketKind::Handshake);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Close(PacketKind::Handshake));
}

/// And one that refused the ClientHello, so that neither a ServerHello nor a Handshake packet ever went: it still owes its close in an
/// Initial packet.
pub proof fn lemma_refused_hello_silent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        !hs_offered(h, cfg, l, a),
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        !close_in(a, PacketKind::Initial) && !space_done(h, cfg, l, a, PacketKind::Initial),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, PacketKind::Initial);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Close(PacketKind::Initial));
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
    if 0 <= at < pkts(h, a).len() && pkts(h, a)[at].k == p.kind && pkts(h, a)[at].pn == p.pn && p.frames.len() == 1 && p.frames[0] is ConnectionClose {
        lemma_same_close_refused(h, cfg, l, a, 0, arbitrary(), p, 0, at);
    }
}

} // verus!
