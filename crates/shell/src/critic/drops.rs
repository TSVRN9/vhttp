//! Packets a server must drop, and closes it may make, that the statement has the other way (docs/areas, mastercheck).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::integ_limit;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
//# A server MUST discard an Initial packet that is carried in a UDP
//# datagram with a payload that is smaller than the smallest allowed
//# maximum datagram size of 1200 bytes.
/// MM-31: an Initial packet after the first, in a datagram under 1200 bytes, may be opened; and the server that drops it, as
/// ours does (`Connection::gate_spec`), breaks `received_ok`.
pub proof fn lemma_small_initial_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone),
        p.kind is Initial,
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
        // what `taken_ok` asks of an Initial packet
        0 <= at < h.len() && h[at] is Recv,
        packet_at(ev_data(h[at]), off),
        ours(h, l, a, p.dcid),
        !discarded(h, cfg, l, a, p.kind),
        !was_opened(a, p.kind, p.pn),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, 0, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !ending(h, cfg, l, b),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen: 0, seen: a.len(), p }),
        !all_opened(h, cfg, l, a, b, at),
{
    assert(a.take(a.len() as int) =~= a);
    assert(taken_ok(h, cfg, l, a, at, off, 0, a.len(), p));
    assert(tries_gen(h, cfg, l, a, p.kind, 0));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.2
//# Any further changes to the Destination Connection ID are only
//# permitted if the values are taken from NEW_CONNECTION_ID frames; if
//# subsequent Initial packets include a different Source Connection ID,
//# they MUST be discarded.
/// MM-32: the same of an Initial packet with another Source Connection ID than the first's.
pub proof fn lemma_other_scid_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone),
        p.kind is Initial,
        p.scid != first_scid(a),
        // what `taken_ok` asks of an Initial packet
        0 <= at < h.len() && h[at] is Recv,
        packet_at(ev_data(h[at]), off),
        ours(h, l, a, p.dcid),
        !discarded(h, cfg, l, a, p.kind),
        !was_opened(a, p.kind, p.pn),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, 0, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !ending(h, cfg, l, b),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen: 0, seen: a.len(), p }),
        !all_opened(h, cfg, l, a, b, at),
{
    assert(a.take(a.len() as int) =~= a);
    assert(taken_ok(h, cfg, l, a, at, off, 0, a.len(), p));
    assert(tries_gen(h, cfg, l, a, p.kind, 0));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# An endpoint MUST NOT forget a connection ID without retiring it,
//# though it MAY choose to treat having connection IDs in need of
//# retirement that exceed this limit as a connection error of type
//# CONNECTION_ID_LIMIT_ERROR.
/// MM-33, too strict: that close has no ground here whatever the client did; ours makes it (`allowed_new_cid_err`,
/// `repeat_limit_hit`, `cid_limit_hit`).
pub proof fn lemma_no_retirement_limit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        !may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
//# NOT refer to the Destination Connection ID field of the packet in
//# which the frame is contained.  The peer MAY treat this as a
//# connection error of type PROTOCOL_VIOLATION.
/// MM-33: nor has the close of a client that retires the ID its packet came to (ours makes it, `rfc_retire_cid_bad`): `q` was
/// issued.
pub proof fn lemma_no_retired_own_id(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, x: Fr, q: u64, i: int)
    requires
        x.f == SpecFrame::RetireConnectionId(q),
        0 <= i < s.len() && (s[i].f matches SpecFrame::NewConnectionId { seq, .. } && seq >= q),
        forall|j: int| 0 <= j < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[j]).f is NewConnectionId),
    ensures
        !frame_broken(cfg, no_id, g, s, x, PROTOCOL_VIOLATION),
        !may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail
//# authentication within the connection, across all keys, exceeds the
//# integrity limit for the selected AEAD, the endpoint MUST immediately
//# close the connection with a connection error of type
//# AEAD_LIMIT_REACHED and not process any more packets.
/// MM-34: the count is of everything the server ever did, not of one connection's failures: past it any connection may be
/// closed. Nothing says that a connection past its own count must be (a MUST; it is no `broken`).
pub proof fn lemma_integrity_by_history(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        h.len() > integ_limit(),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_drop_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, x: Fr, s: Seq<Fr>, i: int)
{
    lemma_no_retirement_limit(h, cfg, l, a);
    if h.len() > integ_limit() {
        lemma_integrity_by_history(h, cfg, l, a);
    }
    if x.f is RetireConnectionId && 0 <= i < s.len() && s[i].f is NewConnectionId && s[i].f->NewConnectionId_seq >= x.f->RetireConnectionId_0 && (
    forall|j: int| 0 <= j < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[j]).f is NewConnectionId)) {
        lemma_no_retired_own_id(h, cfg, l, a, false, Seq::empty(), s, x, x.f->RetireConnectionId_0, i);
    }
    if a.len() > 0 && !(a.last() is Gone) && p.kind is Initial && taken_ok(h, cfg, l, a, at, off, 0, a.len(), p) && (unprotected(
        h,
        cfg,
        l,
        a,
        ev_data(h[at]),
        off,
        p.kind,
        0,
        largest_opened(a, p.kind),
    ) matches Ok((Some(q), _)) && q == p) && !was_opened(b, p.kind, p.pn) && !ending(h, cfg, l, b) {
        assert(a.take(a.len() as int) =~= a);
        if ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM {
            lemma_small_initial_owed(h, cfg, l, a, b, at, off, p);
        }
        if p.scid != first_scid(a) {
            lemma_other_scid_owed(h, cfg, l, a, b, at, off, p);
        }
    }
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
    ) && !ending(h, cfg, l, l.acts) {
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

} // verus!
