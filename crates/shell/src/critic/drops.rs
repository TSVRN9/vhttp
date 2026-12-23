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
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use h3::codes::H3_REQUEST_CANCELLED;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;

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
/// MM-45 (fixed), which was too strict: three PTOs after our own first packet `i` under the new keys, the old ones need not be tried,
/// whether or not the client has used the new ones.
pub proof fn lemma_old_keys_kept_longer_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, gen: nat)
    requires
        gen + 1 == gen_sent(a) && gen_got(a) <= gen_sent(a),
        0 <= i < a.len() && has_gen(a[i], gen + 1),
        time_of(h, a) >= time_of(h, a.take(i + 1)) + three_ptos(h, cfg, l, a.take(i + 1)),
    ensures
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen),
{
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
/// MM-47 (fixed): another packet, `p` at `off`, of the datagram that begins a connection opens under the connection's keys and is
/// passed over for good.
pub proof fn lemma_first_datagram_rest_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, off: nat, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0].acts.len() > 0,
        born(ls[0]) == at,
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
        missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, p),
    ensures
        !received_ok(h, cfg, ls, at),
{
    lemma_packet_missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, p);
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
/// MM-51 (fixed): a datagram whose first packet names another connection by `c` begins this one with a later packet, so that both
/// count its bytes.
pub proof fn lemma_counted_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Life, at: int, off: nat, c: Seq<u8>, p: SpecPlain)
    requires
        dcid_of(ev_data(h[at])) == Some(c),
        p.dcid != c,
    ensures
        !act_ok(h, cfg, y, Seq::empty(), Act::Opened { at, off, gen: 0, seen: 0, p }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// The packet `p` at `off` of `h[at]` opens under the keys before the client's newest, which it used for a lower number.
pub open spec fn older_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, i: int, p: SpecPlain) -> bool {
    &&& p.kind is OneRtt && gen_got(a) > 0
    &&& 0 <= i < a.len() && a[i] is Opened && a[i]->Opened_p.kind is OneRtt && a[i]->Opened_gen == gen_got(a) && a[i]->Opened_p.pn < p.pn
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, (gen_got(a) - 1) as nat, largest_opened(a, p.kind)) matches Ok((Some(q), _))
        && q == p
}

/// MM-67 (fixed), which was too strict: the close with KEY_UPDATE_ERROR that §6.4 demands for it was refused, once the client's
/// newest keys were acknowledged. (Ours never removes that protection: it picks the keys by the packet number.)
pub proof fn lemma_old_keys_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, i: int, p: SpecPlain)
    requires
        older_keys(h, cfg, l, a, at, off, i, p),
        0 <= at < h.len() && h[at] is Recv && ev_now(h[at]) <= time_of(h, a),
        packet_at(ev_data(h[at]), off) && ours(h, l, a, p.dcid) && hs_complete(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
    assert(a[i] is Opened);
    assert(under_old_keys(h, cfg, l, a, at, off, (gen_got(a) - 1) as nat, p));
}

/// Frame `i` received is CRYPTO data in an Initial packet, past all that had come there, and TLS has left that level.
pub open spec fn late_crypto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    let g = frames_in(h, a);
    &&& 0 <= i < g.len() && g[i].k is Initial
    &&& g[i].f matches SpecFrame::Crypto { offset, data } && data.len() > 0 && offset >= in_order_of(
        crypto_chunks(g.take(i), PacketKind::Initial),
    ).len()
    &&& secrets(tls(h, cfg, l, a).1, tls::flight::Level::Handshake) is Some
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# *  If the packet is from a previously installed encryption level, it
//# MUST NOT contain data that extends past the end of previously
//# received data in that flow.  Implementations MUST treat any
//# violations of this requirement as a connection error of type
//# PROTOCOL_VIOLATION.
/// MM-76, too strict: the close that §4.1.3 demands is refused, for no clause of `broken` or `may_close` is about CRYPTO data at a
/// level TLS has left. Ours makes that close (`qsg::tls_step::superseded`). And too weak: `frame_broken` finds no fault with any
/// CRYPTO frame, so a server may pass the violation over.
pub proof fn lemma_late_crypto_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, i: int)
    requires
        late_crypto(h, cfg, l, a, i),
        !broken(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        !may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
    ensures
        !close_ok(h, cfg, l, a, k, false, PROTOCOL_VIOLATION),
        forall|no_id: bool, g: Seq<Fr>, s: Seq<Fr>, c: u64| !#[trigger] frame_broken(cfg, no_id, g, s, frames_in(h, a)[i], c),
{
}

/// TLS gave keys for a level above one it left bytes of unread (it had them in order), or that has bytes received past a gap.
pub open spec fn left_behind(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let (s, ev, _) = tls(h, cfg, l, a);
    ||| secrets(ev, tls::flight::Level::Handshake) is Some && (s.initial.len() > 0 || past_gap(h, a, PacketKind::Initial))
    ||| hs_complete(h, cfg, l, a) && (s.handshake.len() > 0 || past_gap(h, a, PacketKind::Handshake))
}

/// Some CRYPTO byte of `k` was received past the first one missing.
pub open spec fn past_gap(h: Seq<Ev>, a: Seq<Act>, k: PacketKind) -> bool {
    let xs = crypto_chunks(frames_in(h, a), k);
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1.len() > 0 && xs[i].0 + xs[i].1.len() > in_order_of(xs).len()
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
/// MM-76's second ground: that close is refused as well. Ours makes it (`qsg::keychg::key_changes`): a client that sends more in the
/// packet of its ClientHello, or of its Finished.
pub proof fn lemma_left_behind_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        left_behind(h, cfg, l, a),
        !broken(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        !may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
    ensures
        !close_ok(h, cfg, l, a, k, false, PROTOCOL_VIOLATION),
{
}

/// And TLS finds no fault with bytes behind the last message it waits for, so nothing makes a server close.
pub proof fn lemma_left_behind_passes(chains: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, s: tls::server::SpecServerHs, rand: Seq<u8>, acc: Seq<
    tls::flight::SpecTlsEvent,
>)
    requires
        s.phase is Complete,
    ensures
        tls::server::spec_drain(chains, tp, s, tls::flight::Level::Handshake, rand, acc) == (s, Ok::<_, u64>(acc)),
{
}

/// MM-76: and once TLS is handed such bytes in order, the one code allowed is TLS's alert, not the one §4.1.3 names.
pub proof fn lemma_late_crypto_code(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, data: Seq<u8>, r: int)
    ensures
        ({
            let (s, _, stop) = tls(h, cfg, l, a);
            data.len() > 0 && stop is None && s.phase is WaitFinished ==> tls(
                h,
                cfg,
                l,
                a.push(Act::Tls { level: tls::flight::Level::Initial, data, rand: r }),
            ).2 == Some(tls::codes::ALERT_UNEXPECTED_MESSAGE)
        }),
{
    let b = a.push(Act::Tls { level: tls::flight::Level::Initial, data, rand: r });
    assert(b.drop_last() =~= a);
}

/// The client sent two different bytes for one place of a stream.
pub open spec fn data_changed(g: Seq<Fr>, i: int, j: int, o: nat) -> bool {
    &&& 0 <= i < j < g.len()
    &&& g[i].f matches SpecFrame::Stream { stream_id, offset, data, .. } && offset <= o < offset + data.len() && (g[j].f matches SpecFrame::Stream {
        stream_id: x,
        offset: q,
        data: d,
        ..
    } && x == stream_id && q <= o < q + d.len() && d[o - q] != data[o - offset])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# The data at a given offset MUST NOT change if it is sent
//# multiple times; an endpoint MAY treat receipt of different data at
//# the same offset within a stream as a connection error of type
//# PROTOCOL_VIOLATION.
/// MM-84, too strict: that close is refused, of a client that breaks no other rule and sent no frame about connection IDs.
pub proof fn lemma_changed_data_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, i: int, j: int, o: nat)
    requires
        data_changed(frames_in(h, a), i, j, o),
        !broken(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        forall|n: int| 0 <= n < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[n]).f is NewConnectionId),
        forall|n: int, m: int| 0 <= n < a.len() && a[n] is Opened && 0 <= m < a[n]->Opened_p.frames.len() ==> !(#[trigger] a[n]->Opened_p.frames[m]
            is RetireConnectionId),
    ensures
        !close_ok(h, cfg, l, a, k, false, PROTOCOL_VIOLATION),
{
}

/// No NEW_CONNECTION_ID went out.
proof fn lemma_none_issued(s: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
    ensures
        seqs_issued(s) == set![0u64],
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!(s[s.len() - 1].f is NewConnectionId));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !((#[trigger] s.drop_last()[i]).f is NewConnectionId) by {
            assert(!(s[i].f is NewConnectionId));
        }
        lemma_none_issued(s.drop_last());
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// MM-77: the ID our handshake packets carried, number 0, is issued again as number 1: a new ID is compared with those of the
/// NEW_CONNECTION_ID frames before it only, and is drawn when the first was (`fresh_ok`).
pub proof fn lemma_id_issued_twice(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecOutPacket, i: int, j: int, to: Addr)
    requires
        p.frames.len() == 1 && p.frames[0] is NewConnectionId,
    ensures
        ({
            let s = frames_out(h, a);
            let q = a[i]->Sent_ps[j];
            &&& 0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(q.kind is OneRtt)
            &&& p.kind is OneRtt && (p.frames[0] matches SpecFrame::NewConnectionId { seq, retire_prior_to, cid, .. } && seq == 1
                && retire_prior_to == 0 && cid == q.scid)
            &&& forall|n: int| 0 <= n < s.len() ==> !((#[trigger] s[n]).f is NewConnectionId)
            &&& their_tp(tls(h, cfg, l, a).1).active_connection_id_limit >= 2
        }) ==> frame_ok(h, cfg, l, a, frames_out(h, a), p.kind, p.pn, to, p.frames[0]),
{
    let s = frames_out(h, a);
    let g = frames_in(h, a);
    if forall|n: int| 0 <= n < s.len() ==> !((#[trigger] s[n]).f is NewConnectionId) {
        lemma_none_issued(s);
        let two = set![0u64, 1u64];
        assert(our_seqs(s, g).insert(1).subset_of(two));
        vstd::set_lib::lemma_len_subset(our_seqs(s, g).insert(1), two);
        assert(two.len() == 2);
        assert(set![0u64].len() == 1);
    }
}

/// Only closes, without padding.
pub open spec fn closes_only(ps: Seq<SpecOutPacket>) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).padding == 0
    &&& forall|i: int, j: int| #![trigger ps[i].frames[j]] 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint SHOULD limit the rate at which it generates packets in
//# the closing state.
/// MM-68: `sent_allowed`'s window and burst limit are over packets that count, and no close without padding does; `ends` asks for no packet from
/// the client either. So to a validated address a server may repeat its close without end and unprompted.
pub proof fn lemma_closes_unlimited(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        closes_only(ps),
    ensures
        forall|i: int| 0 <= i < ps.len() ==> !(#[trigger] pkt_of(now, to, ps[i])).counts,
        forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames),
{
    assert forall|i: int| 0 <= i < ps.len() implies !eliciting((#[trigger] ps[i]).frames) by {
        assert forall|j: int| 0 <= j < ps[i].frames.len() implies ps[i].frames[j] is ConnectionClose by {}
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Recipients of unknown stream types MUST
//# either abort reading of the stream or discard incoming data without
//# further processing.
/// MM-69, too strict: only the second choice is allowed, for no STOP_SENDING may name a client's unidirectional stream.
pub proof fn lemma_unknown_stream_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, c: u64)
    requires
        id % 4 == 2,
    ensures
        !frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::StopSending { stream_id: id, error_code: c }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Servers SHOULD send a GOAWAY frame when the closing of a connection
//# is known in advance, even if the advance notice is small, so that the
//# remote peer can know whether or not a request has been partially
//# processed.
/// MM-70: as soon as the operator asked it to stop, a server may close every connection with no word of the requests it dropped:
/// nothing past the SETTINGS was ever written on its control stream.
pub proof fn lemma_stop_without_goaway(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        last_tick(a) matches Some(t) && stopped(h, t),
        l.out[3].len() <= h3::conn::spec_control::ctrl_preamble().len(),
        !must_close(h, cfg, l, a),
        !(closed_by_us(h, a) is Some),
    ensures
        close_ok(h, cfg, l, a, PacketKind::OneRtt, true, h3::codes::H3_NO_ERROR),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.2
//# Therefore, a receiver MUST NOT wait for a
//# STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
//# MAX_STREAM_DATA or MAX_DATA frame; doing so could result in the
//# sender being blocked for the rest of the connection.
/// MM-71: the client's control stream and its QPACK streams may fill their window and get no more, for ever: credit on a stream is
/// owed for request streams alone.
pub proof fn lemma_uni_credit_never(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 2,
        high_all(frames_in(h, a)) < max_data(kept_out(h, a), cfg.params@.initial_max_data),
    ensures
        !owes_credit(h, cfg, l, a, id),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
/// MM-72: the parameters sent are the configuration's, and no clause asks anything of those: with no unidirectional stream allowed,
/// no client can open its control stream.
pub proof fn lemma_no_uni_streams(h: Seq<Ev>, cfg: SpecConfig, l: Life, scid: Seq<u8>)
    requires
        cfg.params@.initial_max_streams_uni < 3,
        tp_ok(h, cfg, l, scid),
    ensures
        rfc_transport_params(l.tp, false) matches Ok(t) && t.initial_max_streams_uni < 3,
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
/// MM-73, too strict, and ours does not meet it: a client whose SETTINGS allow no header as large as the response's gets a
/// RESET_STREAM with H3_REQUEST_CANCELLED from ours. That frame is refused, whatever the client's SETTINGS say.
pub proof fn lemma_cancelled_for_size(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, n: u64)
    requires
        rfc_request_stream(h3_seen(h, l, a).req[id], h3_read(a, id).1).1 is None,
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id: id, error_code: H3_REQUEST_CANCELLED }) == 0,
        !reset_by(frames_in(h, a), id),
    ensures
        !frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: H3_REQUEST_CANCELLED, final_size: n }),
{
}

/// And the response is owed all the same.
pub proof fn lemma_owed_whatever_size(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id) && !clogged(h, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::fixed::lemma_reply_debt(h, cfg, l, a, until, id);
    crate::critic::fixed::lemma_debt(h, cfg, l, a, until, Duty::Reply(id));
}

} // verus!
