//! E. Progress, of a wait of an open connection: what `asleep_ok` asks, duty by duty as each is proved of the server's own lives
//! (`lifted`). That the connection was open when the wait began is told by what became of it (`open_from`): it went on (`works_on`,
//! slept.rs), or it timed out later; or by its acts until then, which give no reason why it should be over (`open_then`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::api::recovery::{MAX_RECORDS, N_DATA};

verus! {

/// A packet neither acknowledged nor lost has data of stream `id`.
pub open spec fn airborne(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    let fo = frames_out(h, a);
    exists|i: int|
        0 <= i < fo.len() && !is_acked(a, (#[trigger] fo[i]).k, fo[i].pn) && !is_lost(a, fo[i].k, fo[i].pn) && (fo[i].f matches SpecFrame::Stream {
            stream_id,
            data,
            ..
        } && stream_id == id && data.len() > 0)
}

/// The client's credit has no room for the next byte of stream `id` or of the connection's (RFC 9000 §4.1); or no full piece is left of the
/// connection's and a stream that has bytes to send is behind its own short pieces, one of them on its way. Credit left, however little, with
/// nothing on its way is the server's own to send into: the client may give no more before it has those bytes.
pub open spec fn unfunded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    let ev = tls(h, cfg, l, a).1;
    let (s, g) = (frames_out(h, a), frames_in(h, a));
    ||| may_send(ev, g, id) <= high(s, id)
    ||| may_send_all(ev, g) <= high_all(s)
    ||| may_send_all(ev, g) - high_all(s) < quic::ranges::FLOOR && exists|j: u64| #[trigger] stuck(h, l, a, j)
}

/// Stream `id` has bytes that the client has yet to acknowledge: a packet in flight has some, or they are not sent, for want of its credit.
/// Bytes never sent that have credit are the server's own to send, however many streams have them.
pub open spec fn busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    airborne(h, a, id) || l.out.contains_key(id) && high(frames_out(h, a), id) < l.out[id].len() && unfunded(h, cfg, l, a, id)
}

/// Ten other streams have, `js`: as many as we keep bytes to send again for.
pub open spec fn ten_busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, js: Seq<u64>, id: u64) -> bool {
    &&& js.len() >= quic::streams::BUFFERS && js.no_duplicates() && !js.contains(id)
    &&& forall|i: int| 0 <= i < js.len() ==> busy(h, cfg, l, a, #[trigger] js[i])
}

/// Ten streams have: there is no room for the bytes of another.
#[verifier::opaque]
pub open spec fn all_busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|js: Seq<u64>, id: u64| #[trigger] ten_busy(h, cfg, l, a, js, id)
}

/// Request stream `id` is to be reset for what the client sent on it: its bytes, some of them or the FIN alone read, end in a stream error and have no response; or
/// the client reset it, or allows no header section as large as the response's, and nothing sent before waits for the client.
#[verifier::opaque]
pub open spec fn cut_ground(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    !answered(h, cfg, l, a, id) && {
        ||| (h3_read(a, id).0 > 0 || h3_read(a, id).1) && stream_error(h, a, id)
        ||| !clogged(h, l, a) && !all_busy(h, cfg, l, a) && (over_their_limit(h, cfg, l, a, id) || h3_read(a, id).0 > 0 && reset_by(frames_in(h, a), id))
    }
}

/// More than a whole queue less one full piece was sent of stream `id` from byte `o` on, which is on its way: as much as we keep to send again.
pub open spec fn queue_out(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    on_way(h, a, id, o) && high(frames_out(h, a), id) - o > quic::send_stream::STREAM_SEND_CAP - quic::ranges::FLOOR
}

/// Stream `j` has bytes never sent, and waits behind its own short pieces.
pub open spec fn stuck(h: Seq<Ev>, l: Life, a: Seq<Act>, j: u64) -> bool {
    &&& l.out.contains_key(j) && high(frames_out(h, a), j) < l.out[j].len()
    &&& exists|s: Seq<int>, o: nat| #[trigger] short_run(h, a, j, s, o)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13
//# A sender
//# MAY wait for a short period of time to collect multiple frames before
//# sending a packet that is not maximally packed, to avoid sending out
//# large numbers of small packets.
/// What new bytes of stream `id` may wait for (`able`): always the client, whose acknowledgement (or our finding a loss) ends it.
/// They are `kept_back`; or a whole queue of the stream is out; or the connection's credit has no
/// full piece left and a stream that has bytes to send is behind its own short pieces; or the control stream is behind its own, however much
/// `l` writes on it later (a GOAWAY); or ten other streams have bytes the client has yet to acknowledge. A server with nothing in flight and
/// none of the ten never waits.
#[verifier::opaque]
pub open spec fn held_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    ||| kept_back(h, cfg, l, a, id)
    ||| exists|o: nat| #[trigger] queue_out(h, a, id, o)
    ||| id == 3 && exists|s: Seq<int>, o: nat| #[trigger] short_run(h, a, id, s, o)
    ||| may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) - high_all(frames_out(h, a)) < quic::ranges::FLOOR && exists|j: u64| #[trigger] stuck(h, l, a, j)
    ||| exists|js: Seq<u64>| #[trigger] ten_busy(h, cfg, l, a, js, id)
}

/// The duties proved: what was received is used, by TLS, by HTTP/3 and by the congestion controller; and a 1-RTT probe goes out when its
/// timeout expires. And of what is sent until it is acknowledged (RFC 9000 §13.3): HANDSHAKE_DONE while the table of packets sent holds any place
/// (`tracked` below MAX_RECORDS; row echo-held-records), RETIRE_CONNECTION_ID, STOP_SENDING, and
/// (by a server whose configuration lets a client speak HTTP/3) the client's credit, for the connection, for each stream and for more
/// request streams; and each byte of a stream, and its end, sent before or never (`able` has what a new one may wait for); and a RESET_STREAM once it was
/// sent, one the client asked for (§3.5), one of a request in error or given up (`cut_ground`, of one that delivered its FIN alone too), and one of
/// a request read of that a GOAWAY of ours excludes, sent (`turned_away`) or not yet (`turns_away`). Every request read has its response (RFC 9114 §4.1), when a full datagram may go and the streams
/// are not `all_busy`. HTTP/3's control stream is written once the handshake is complete, and the path the client is on, or left, is challenged (not yet that a second challenge, of 1200 bytes,
/// follows an answered short one: `owes_wide`, RFC 9000 §8.2.1). No PATH_RESPONSE is owed where a full datagram
/// may go, however full the table of packets sent: over a full one the server closes (`may_close`, row echo-held-records). The wait ends by the time
/// of `timer_at`.
/// Of the handshake's own packets, their CRYPTO data only once it was complete, their probes from the client's first Handshake packet on
/// (`under_way`); and of the CRYPTO data from then on, that each byte already sent was acknowledged or is in a packet not lost (`crypto_sent`), and,
/// while none of it is out (`crypto_out`), that all of it was sent; and so while `FLOOR` bytes or more were never sent and none acknowledged
/// (`crypto_unheld`). Before that packet, so of its probes and of the Handshake level's CRYPTO data, while what the client sent leaves room for
/// a full datagram (`early`).
pub open spec fn lifted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    ||| d matches Duty::Challenge(x) && !owes_wide(h, cfg, l, a, x)
    ||| d is Control || d is Tls || d is Read || d is Fin || d is Settle || d is Stop
    ||| d is Done && tracked(h, cfg, l, a) < MAX_RECORDS
    ||| d is Echo
    ||| d is Retire
    ||| past_handshake(h, cfg, l, a, d)
    ||| d matches Duty::Probe(k, _) && k is OneRtt
    ||| under_way(h, cfg, l, a, d)
    ||| early(h, cfg, l, a, d)
    ||| params_ok(cfg) && (d is Data || d is StreamData || d is Streams)
    ||| d is Stream
    ||| d matches Duty::Reset(id) && (reset_by(frames_out(h, a), id) || stopped_by(frames_in(h, a), id) || cut_ground(h, cfg, l, a, id) || (turned_away(
        h,
        l,
        a,
        id,
    ) || turns_away(h, l, a, id)) && h3_read(a, id).0 > 0)
    ||| d is Reply && hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && !all_busy(h, cfg, l, a)
    ||| d matches Duty::Wake(t) && timer_at(h, cfg, l, a, t)
}

/// By `t` a packet that an acknowledged one passed is lost; or an ACK of a 1-RTT packet is due (RFC 9000 §13.2.1); or `t` is when the 1-RTT
/// probe timeout expires and no loss timer is owed first (RFC 9002 §6.2.1 has the probe wait for it): no packet in flight was passed by an
/// acknowledged one (`unpassed`), or some packet in flight is older than the threshold, by which that timer would have run; not of a
/// connection with no packet number left, which can send no probe; or the connection has been idle too long (RFC 9000 §10.1).
#[verifier::opaque]
pub open spec fn timer_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    let k = PacketKind::OneRtt;
    t < u64::MAX && {
        ||| lost_at(h, cfg, l, a, t)
        ||| ack_by(h, cfg, l, a, t)
        ||| {
            &&& pto_at(h, cfg, l, a, k) == Some(t) && hs_complete(h, cfg, l, a) && !spent(h, cfg, l, a)
            &&& unpassed(h, cfg, l, a, k) || aged_by(h, cfg, l, a, k, t)
        }
        ||| hs_pto_at(h, cfg, l, a, t)
        ||| hs_ack_by(h, cfg, l, a, t)
        ||| first_pto_at(h, cfg, l, a, t)
        ||| first_ack_by(h, cfg, l, a, t)
        ||| idle_at(h, cfg, l, a, true) == Some(t)
    }
}

/// So of the Handshake space's, while its probe is one of `under_way`.
pub open spec fn hs_pto_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    let k = PacketKind::Handshake;
    &&& pto_at(h, cfg, l, a, k) == Some(t) && under_way(h, cfg, l, a, Duty::Probe(k, 0))
    &&& unpassed(h, cfg, l, a, k) || aged_by(h, cfg, l, a, k, t)
}

/// `t` is when a Handshake packet came that elicits an ACK and that none sent has acknowledged, before the handshake is complete: "immediately"
/// (RFC 9000 §13.2.1). While the Handshake key may seal one more packet, as of `under_way`.
pub open spec fn hs_ack_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    under_way(h, cfg, l, a, Duty::Probe(PacketKind::Handshake, 0)) && exists|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i)
        && a[i]->Opened_p.kind is Handshake && t == time_of(h, a.take(i))
}

/// So of the Initial and Handshake spaces before the client's first Handshake packet, while their probes are of `early`; one loss timer of the Initial
/// space, had an ACK set it, would hold both.
pub open spec fn first_pto_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    let i = PacketKind::Initial;
    &&& exists|k: PacketKind| #[trigger] pto_at(h, cfg, l, a, k) == Some(t) && early(h, cfg, l, a, Duty::Probe(k, 0))
    &&& unpassed(h, cfg, l, a, i) || aged_by(h, cfg, l, a, i, t)
}

/// And of an Initial packet, not the first act of all (`time_of` has no time before that), as of `hs_ack_by`.
pub open spec fn first_ack_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    early(h, cfg, l, a, Duty::Probe(PacketKind::Initial, 0)) && exists|i: int| 0 < i < a.len() && #[trigger] unacked(h, cfg, l, a, i)
        && a[i]->Opened_p.kind is Initial && t == time_of(h, a.take(i))
}

/// `t` is our max_ack_delay after a 1-RTT packet came that elicits an ACK and that none sent has acknowledged.
pub open spec fn ack_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    hs_complete(h, cfg, l, a) && exists|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && a[i]->Opened_p.kind is OneRtt && t == time_of(
        h,
        a.take(i),
    ) + cfg.params@.max_ack_delay * 1000
}

/// No packet of `k` in flight was passed by one that an ACK frame named: all of them, if it named none.
#[verifier::opaque]
pub open spec fn unpassed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) ==> !(
    top_named(frames_in(h, a), k) matches Some(v) && pkts(h, a)[i].pn < v)
}

/// At `t` some packet of `k` in flight is as old as the time threshold.
pub open spec fn aged_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, t: int) -> bool {
    loss_wait(h, cfg, l, a, k) matches Some((_, d)) && exists|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].counts
        && outstanding(h, cfg, l, a, pkts(h, a)[i]) && pkts(h, a)[i].time + d <= t
}

/// CRYPTO data, or a probe of the handshake's packets, once the handshake is complete.
pub open spec fn past_handshake(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    hs_complete(h, cfg, l, a) && (d is Crypto || (d matches Duty::Probe(k, _) && !(k is OneRtt)))
}

/// CRYPTO data of `k` is in a packet neither acknowledged nor lost.
pub open spec fn crypto_out(h: Seq<Ev>, a: Seq<Act>, k: PacketKind) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).k == k && (frames_out(h, a)[i].f matches SpecFrame::Crypto { data, .. }
        && data.len() > 0) && !is_acked(a, k, frames_out(h, a)[i].pn) && !is_lost(a, k, frames_out(h, a)[i].pn)
}

/// Some packet of `k` sent carried byte `o` of its CRYPTO data.
pub open spec fn crypto_sent(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, o: nat) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).k == k && (frames_out(h, a)[i].f matches SpecFrame::Crypto { offset, data }
        && offset <= o < offset + data.len())
}

/// At least `FLOOR` bytes of the CRYPTO data of `k` were never sent, and no ACK frame that came names a packet of `k` with CRYPTO data: then
/// neither the count of short pieces nor the record of the ranges acknowledged can hold a byte back (RFC 9000 §13).
pub open spec fn crypto_unheld(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    let n = tls_messages(tls(h, cfg, l, a).1, level_of(k)).len();
    &&& n >= quic::ranges::FLOOR && !crypto_sent(h, a, k, (n - quic::ranges::FLOOR) as nat)
    &&& forall|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).k == k && (frames_out(h, a)[i].f matches SpecFrame::Crypto { data, .. }
        && data.len() > 0) ==> !ack_got(h, a, k, frames_out(h, a)[i].pn)
}

/// A probe of the handshake's packets, or a byte of their CRYPTO data that was sent, or while none of it is out, or while nothing can hold it back (`crypto_unheld`), before the handshake is complete, once a Handshake packet of the client's validated its address (RFC
/// 9000 §8.1), while the Handshake key may seal one more (RFC 9001 §6.6): `spent` counts the datagrams each key sealed a packet of, this the
/// packets.
pub open spec fn under_way(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    &&& (d matches Duty::Probe(k, _) && !(k is OneRtt)) || (d matches Duty::Crypto(k, o) && !(k is OneRtt) && (!crypto_out(h, a, k) || crypto_sent(h, a, k, o) || crypto_unheld(h, cfg, l, a, k)))
    &&& !hs_complete(h, cfg, l, a) && discarded(h, cfg, l, a, PacketKind::Initial)
    &&& count_of(pkts(h, a), PacketKind::Handshake) < quic::api_spec::p4d::conf_limit()
}

/// The acts `a` took the datagram `h[e]` up: they opened a packet of it, or refused one.
pub open spec fn drawn_on(a: Seq<Act>, e: int) -> bool {
    exists|i: int| 0 <= i < a.len() && (((#[trigger] a[i]) matches Act::Opened { at, .. } && at == e) || (a[i] matches Act::Refused { at, .. } && at == e))
}

/// The bytes of the datagrams among the first `n` events that came from `from` and that `a` took up: no more than `bytes_from`, which has those
/// of which no packet opened too (row owes-pathless).
pub open spec fn bytes_taken(h: Seq<Ev>, a: Seq<Act>, n: nat, from: Addr) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        bytes_taken(h, a, (n - 1) as nat, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && drawn_on(a, n - 1) => bytes.len(),
            _ => 0,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// Three times what `a` took up from `x` leaves room for a full datagram to it, its count below what 64 bits hold.
pub open spec fn heard_room(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    &&& bytes_to(h, a, x) + MIN_INITIAL_DATAGRAM <= 3 * bytes_taken(h, a, h.len(), x)
    &&& bytes_to(h, a, x) + MIN_INITIAL_DATAGRAM <= u64::MAX
}

/// Before the handshake is complete the Handshake space may send: the client's address is validated, or what came from it leaves room; and the
/// key may seal one packet more.
pub open spec fn hs_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& !hs_complete(h, cfg, l, a) && count_of(pkts(h, a), PacketKind::Handshake) < quic::api_spec::p4d::conf_limit()
    &&& discarded(h, cfg, l, a, PacketKind::Initial) || heard_room(h, a, current_path(h, cfg, l, a))
}

/// Before the client's first Handshake packet, while what came from it leaves room for a full datagram: a probe of the handshake's packets (in the
/// Handshake space, once some CRYPTO data was sent there), or a byte of the Handshake level's CRYPTO data, as of `under_way`.
pub open spec fn early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    let k = PacketKind::Handshake;
    &&& !hs_complete(h, cfg, l, a) && !discarded(h, cfg, l, a, PacketKind::Initial) && heard_room(h, a, current_path(h, cfg, l, a))
    &&& match d {
        Duty::Probe(j, _) => !(j is OneRtt) && (j is Handshake ==> crypto_sent(h, a, k, 0)) && count_of(pkts(h, a), j) < quic::api_spec::p4d::conf_limit(),
        Duty::Crypto(j, o) => j is Handshake && (!crypto_out(h, a, k) || crypto_sent(h, a, k, o) || crypto_unheld(h, cfg, l, a, k)) && count_of(pkts(h, a), k)
            < quic::api_spec::p4d::conf_limit(),
        _ => false,
    }
}

/// `asleep_ok` of the duties `lifted`.
#[verifier::opaque]
pub open spec fn rested_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    forall|d: Duty| lifted(h, cfg, l, a, d) ==> !#[trigger] owes(h, cfg, l, a, until, d)
}

/// The state of the connection was dropped for no ground but that its time was up (`gone_else` and `failed_shut` have the others, as in
/// `gone_waited`; `waited_at` the time), and that
/// had not come at any of its first `n` acts: it was open then, though it did nothing more.
#[verifier::opaque]
pub open spec fn timed_later(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& l.acts.len() > 0 && (l.acts.last() matches Act::Gone { at } && !gone_else(h, l.acts.drop_last(), at))
    &&& !failed_shut(h, cfg, l, l.acts.drop_last())
    &&& time_of(h, l.acts.drop_last()) < u64::MAX
    &&& forall|m: int| 0 <= m <= n ==> !#[trigger] waited_at(h, cfg, l, l.acts.drop_last(), m)
}

/// The connection was open after its first `n` acts: later it did what only an open one does, or it timed out, later.
pub open spec fn open_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    works_on(l.acts, n) || timed_later(h, cfg, l, n)
}

/// Or nothing that it had done or that had come before `h[at]` gives a reason why it should be over (`end_known`): a connection that is not
/// open has one. So the wait counts whatever became of the connection: its client closed it later, or the history ends.
pub open spec fn open_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    open_from(h, cfg, l, a.len() as int) || !end_known(h, cfg, l, a, at)
}

/// ... of the wait before the clock read `h[at]`, if the connection was open then: by the history as it was then, as `life_ok` asks.
pub open spec fn rested_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, until: Option<u64>) -> bool {
    until_tick(l, at) matches Some(a) ==> open_then(h, cfg, l, a, at) ==> rested_ok(h.take(at), cfg, l, a, until)
}

/// The server never waited with one of them to do.
#[verifier::opaque]
pub open spec fn rests(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> rested_by(h, cfg, l, at, until))
}


/// The duties of `lifted` that are said of any client, one that moved too (row mm-left-path): what was received is used, and HTTP/3's
/// control stream is written; and once the handshake is complete, no CRYPTO data and no probe of the handshake's packets is owed.
pub open spec fn anywhere(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    d is Tls || d is Read || d is Fin || d is Control || past_handshake(h, cfg, l, a, d)
}

#[verifier::opaque]
pub open spec fn anywhere_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    forall|d: Duty| anywhere(h, cfg, l, a, d) ==> !#[trigger] owes(h, cfg, l, a, until, d)
}

/// Up to the clock read `h[at]`, by the acts `a`, the client of `l` had stayed at the address `x`: `one_address`, of what had come and been
/// done by then.
pub open spec fn stayed_till(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int, x: Addr) -> bool {
    &&& forall|e: int| 0 <= e < at && #[trigger] h[e] is Recv && came_for(h, l, e) ==> ev_peer(h[e]) == x
    &&& forall|i: int| 0 <= i < a.len() ==> match #[trigger] a[i] {
        Act::Opened { at, p, .. } => ev_peer(h[at]) == x && forall|n: int| 0 <= n < p.frames.len() ==> !((#[trigger] p.frames[n]) is PathResponse),
        Act::Refused { at, .. } => ev_peer(h[at]) == x,
        Act::Dropped { .. } | Act::Path { .. } => false,
        _ => true,
    }
}

/// Every duty of `lifted`, at a wait before which the client had not moved, whatever it did later.
pub open spec fn rested_till(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, until: Option<u64>) -> bool {
    forall|x: Addr| #[trigger] stayed_till(h, l, a, at, x) ==> rested_ok(h.take(at), cfg, l, a, until)
}

/// ... of the wait before the clock read `h[at]`, if the connection was open then: it went on, or nothing gives a reason why it should be
/// over. The duties of `anywhere`, and all of `lifted` while the client had not moved. Not said, unlike `rested_by`: of one that had such a reason, did no more and timed out later (`timed_later`).
pub open spec fn anywhere_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, until: Option<u64>) -> bool {
    until_tick(l, at) matches Some(a) ==> works_on(l.acts, a.len() as int) || !end_known(h, cfg, l, a, at) ==> anywhere_ok(h.take(at), cfg, l, a, until) && rested_till(
        h,
        cfg,
        l,
        a,
        at,
        until,
    )
}

/// The server never waited with one of them to do, wherever its client was.
#[verifier::opaque]
pub open spec fn rests_anywhere(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> anywhere_by(h, cfg, l, at, until))
}

/// `rests` says it of the lives it is said of: the critics' lawful history needs no more.
pub proof fn lemma_rests_anywhere_too(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        rests(h, cfg, l),
    ensures
        rests_anywhere(h, cfg, l),
{
    reveal(rests);
    reveal(rests_anywhere);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> anywhere_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            assert(rested_by(h, cfg, l, at, until));
            if until_tick(l, at) is Some {
                let a = until_tick(l, at)->0;
                if works_on(l.acts, a.len() as int) || !end_known(h, cfg, l, a, at) {
                    assert(open_then(h, cfg, l, a, at));
                    reveal(rested_ok);
                    reveal(anywhere_ok);
                    assert forall|d: Duty| anywhere(h.take(at), cfg, l, a, d) implies !#[trigger] owes(h.take(at), cfg, l, a, until, d) by {
                        assert(lifted(h.take(at), cfg, l, a, d));
                    }
                    assert(rested_till(h, cfg, l, a, at, until));
                }
            }
        }
    }
}

} // verus!
