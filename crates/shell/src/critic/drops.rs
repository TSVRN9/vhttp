//! Packets a server must drop, and closes it may make, that the statement has the other way (docs/areas, mastercheck).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::{integ_limit, ku_close_at};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-31 (fixed): an Initial packet after the first is opened out of a datagram under 1200 bytes (RFC 9000 §14.1).
pub proof fn lemma_small_initial_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        p.kind is Initial,
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// MM-32 (fixed): an Initial packet with another Source Connection ID than the first's is opened (§7.2).
pub proof fn lemma_other_scid_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0,
        p.kind is Initial,
        p.scid != first_scid(a),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// MM-33 (fixed), which was too strict: the close for a client that lets IDs to retire pile up has its ground (§5.1.2), and no
/// other.
pub proof fn lemma_no_retirement_limit_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR) == (seqs_issued(frames_in(h, a)).filter(
            |q: u64| told_to_retire(frames_in(h, a), q) && !retire_acked(h, a, q),
        ).len() > 2 * cfg.params@.active_connection_id_limit),
{
}

/// MM-33 (fixed): so has the close of a client that retires the ID its packet came to (§19.16).
pub proof fn lemma_no_retired_own_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int, q: u64)
    requires
        0 <= i < a.len() && a[i] is Opened && 0 <= j < a[i]->Opened_p.frames.len(),
        a[i]->Opened_p.frames[j] == SpecFrame::RetireConnectionId(q),
        our_id(h, a, q, a[i]->Opened_p.dcid),
    ensures
        may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
{
}

/// MM-34 (fixed): a connection is closed for the integrity limit that its own packets are far from (RFC 9001 §6.6).
pub proof fn lemma_integrity_by_history_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packets_got(h, cfg, l, turn_end(h, a)) <= integ_limit(),
        sealed(a, PacketKind::OneRtt, gen_sent(a)) < ku_close_at(),
    ensures
        !may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
/// MM-45, too strict: "no more than" is read as "no less than": a packet under the old keys must be opened until three PTOs
/// after the client's first packet under the new ones, however long ago the server began them. Ours counts from its own update
/// (`rotated`'s `prev_until`) and drops the keys sooner.
pub proof fn lemma_old_keys_kept_longer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        p.kind is OneRtt,
        gen + 1 == gen_sent(a) && gen_got(a) <= gen_sent(a),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen: g, p: q, .. } ==> q.kind is OneRtt && g == gen + 1
            ==> time_of(h, a) < time_of(h, a.take(i + 1)) + three_ptos(h, cfg, l, a.take(i + 1))),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    assert(tries_gen(h, cfg, l, a, p.kind, gen));
    lemma_owed_open(h, cfg, l, a, b, at, off, gen, p);
}

/// A packet that opens under keys to be tried, and was not opened, breaks `all_opened`.
proof fn lemma_owed_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
}

/// MM-45, called.
pub proof fn lemma_key_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain)
{
    let gen = (gen_sent(a) - 1) as nat;
    if p.kind is OneRtt && gen + 1 == gen_sent(a) && gen_got(a) <= gen_sent(a) && (forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened {
        gen: g,
        p: q,
        ..
    } ==> q.kind is OneRtt && g == gen + 1 ==> time_of(h, a) < time_of(h, a.take(i + 1)) + three_ptos(h, cfg, l, a.take(i + 1)))) && taken_ok(
        h,
        cfg,
        l,
        a,
        at,
        0,
        gen,
        a.len(),
        p,
    ) && (unprotected(h, cfg, l, a, ev_data(h[at]), 0, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p) && !was_opened(
        l.acts,
        p.kind,
        p.pn,
    ) && !forgotten(a, p.kind, p.pn) && !ending(h, cfg, l, l.acts) {
        lemma_old_keys_kept_longer(h, cfg, l, a, l.acts, at, 0, gen, p);
    }
}

/// The packet `p` at `off` of the datagram `h[at]` opens under the connection's first keys after `a`, and by `b` was passed over.
#[verifier::opaque]
pub open spec fn missed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain) -> bool {
    &&& gen_got(a) == 0 && gen_sent(a) == 0
    &&& taken_ok(h, cfg, l, a, at, off, 0, a.len(), p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, 0, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p
    &&& !was_opened(b, p.kind, p.pn)
    &&& !forgotten(a, p.kind, p.pn)
    &&& !ending(h, cfg, l, b)
}

/// No later datagram may be treated so.
pub proof fn lemma_packet_missed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        missed(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    reveal(missed);
    assert(tries_gen(h, cfg, l, a, p.kind, 0));
    lemma_owed_open(h, cfg, l, a, b, at, off, 0, p);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// MM-47: the datagram that begins a connection owes nothing but its first packet: another packet in it, `p` at `off`, opens
/// under the connection's keys and is passed over for good. `lemma_packet_missed`: in a later datagram that is refused.
pub proof fn lemma_first_datagram_rest(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, off: nat, p: SpecPlain)
    requires
        ls.len() == 1,
        born(ls[0]) == at,
        until_tick(ls[0], tick_of(h, at)) is None,
        !names_none(h, cfg, ls, at),
        off > 0 && missed(h, cfg, ls[0], ls[0].acts.take(1), ls[0].acts, at, off, p),
    ensures
        received_ok(h, cfg, ls, at),
{
    crate::critic::hello::lemma_received_by_birth(h, cfg, ls, at);
}

/// MM-47, called.
pub proof fn lemma_rest_finding(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, off: nat, p: SpecPlain)
{
    if ls.len() == 1 && missed(h, cfg, ls[0], ls[0].acts.take(1), ls[0].acts, at, off, p) {
        lemma_packet_missed(h, cfg, ls[0], ls[0].acts.take(1), ls[0].acts, at, off, p);
        if born(ls[0]) == at && until_tick(ls[0], tick_of(h, at)) is None && !names_none(h, cfg, ls, at) && off > 0 {
            lemma_first_datagram_rest(h, cfg, ls, at, off, p);
        }
    }
}

/// A datagram's bytes count for a connection it names, or begins.
proof fn lemma_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, c: Seq<u8>)
    requires
        0 <= at < h.len() && h[at] is Recv,
        dcid_of(ev_data(h[at])) == Some(c),
        names(h, cfg, l, at, c) || at == born(l),
    ensures
        bytes_from(h, cfg, l, (at + 1) as nat, ev_peer(h[at])) == bytes_from(h, cfg, l, at as nat, ev_peer(h[at])) + ev_data(h[at]).len(),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers
//# SHOULD ignore any subsequent packets with a different Destination
//# Connection ID than the first packet in the datagram.
/// MM-51: a datagram whose first packet names connection `x` may begin another, `y`, with a later packet of another ID, and
/// both count its bytes: twice what came, so six times may go to an address not validated.
pub proof fn lemma_counted_twice(h: Seq<Ev>, cfg: SpecConfig, x: Life, y: Life, at: int, off: nat, c: Seq<u8>, p: SpecPlain)
    requires
        0 <= at < h.len() && h[at] is Recv,
        dcid_of(ev_data(h[at])) == Some(c),
        names(h, cfg, x, at, c),
        p.kind is Initial && p.dcid == y.odcid && p.dcid.len() >= 8 && p.dcid != c,
        opened_ok(h, cfg, y, Seq::empty(), at, off, 0, 0, p),
        y.acts.len() > 0 && y.acts[0] == (Act::Opened { at, off, gen: 0, seen: 0, p }),
    ensures
        act_ok(h, cfg, y, Seq::empty(), y.acts[0]),
        bytes_from(h, cfg, x, (at + 1) as nat, ev_peer(h[at])) == bytes_from(h, cfg, x, at as nat, ev_peer(h[at])) + ev_data(h[at]).len(),
        bytes_from(h, cfg, y, (at + 1) as nat, ev_peer(h[at])) == bytes_from(h, cfg, y, at as nat, ev_peer(h[at])) + ev_data(h[at]).len(),
{
    lemma_counted(h, cfg, x, at, c);
    lemma_counted(h, cfg, y, at, c);
    reveal(crate::critic::alert::opened_fine);
    crate::critic::alert::lemma_opened_act(h, cfg, y, Seq::empty(), at, off, 0, 0, p);
    reveal(crate::critic::alert::act_fine);
}

/// The same, for `account::lemma_account_findings`.
pub proof fn lemma_twice_finding(h: Seq<Ev>, cfg: SpecConfig, x: Life, y: Life, at: int, off: nat, c: Seq<u8>, p: SpecPlain)
{
    if 0 <= at < h.len() && h[at] is Recv && dcid_of(ev_data(h[at])) == Some(c) && names(h, cfg, x, at, c) && p.kind is Initial && p.dcid == y.odcid
        && p.dcid.len() >= 8 && p.dcid != c && opened_ok(h, cfg, y, Seq::empty(), at, off, 0, 0, p) && y.acts.len() > 0 && y.acts[0] == (
    Act::Opened { at, off, gen: 0, seen: 0, p }) {
        lemma_counted_twice(h, cfg, x, y, at, off, c, p);
    }
}

} // verus!
