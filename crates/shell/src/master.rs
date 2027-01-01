//! The master theorem's statement: what the shipped server does, for every history it can reach. docs/master-theorem.md
//! says which clause is proved, partial or missing.
//!
//! What a reader has to trust here: the history `Ev` (every datagram and time in and out), the configuration, and the RFCs'
//! spec fns over bytes. `Life` is a witness, not a claim: one connection's account of the history, as the acts of its
//! life in order. The theorem says that an account exists, and every act in it is checked against the bytes of the
//! history and the RFCs, so nothing about the implementation's own state appears.
//!
//! This file holds the witness (`Act`, `Life`), what makes it an account of the history (`act_ok`, `life_ok`, `accounts`), and
//! the statement (`master`). Each clause is a file: `http` (A), `opened`, `sent`, `recovery` and `limits` (B), `handshake` (C),
//! `errors` (D), `progress` (E); F and G are at the end of this one. `acts` is the vocabulary they share.
use vstd::prelude::*;

pub mod acts;
pub mod errors;
pub mod gone;
pub mod handshake;
pub mod http;
pub mod limits;
pub mod opened;
pub mod progress;
pub mod recovery;
pub mod rests;
pub mod sent;
pub mod slept;

#[allow(unused_imports)]
pub use acts::*;
#[allow(unused_imports)]
pub use errors::*;
#[allow(unused_imports)]
pub use gone::*;
#[allow(unused_imports)]
pub use handshake::*;
#[allow(unused_imports)]
pub use http::*;
#[allow(unused_imports)]
pub use limits::*;
#[allow(unused_imports)]
pub use opened::*;
#[allow(unused_imports)]
pub use progress::*;
#[allow(unused_imports)]
pub use recovery::*;
#[allow(unused_imports)]
pub use rests::*;
#[allow(unused_imports)]
pub use sent::*;
#[allow(unused_imports)]
pub use slept::*;
#[allow(unused_imports)]
use crate::io::{OPEN_LEN, RAND_POOL};
#[cfg(verus_keep_ghost)]
use crate::mem_ask::{m_turn, BOOT_MEM, TURN_MEM};
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::refusal::rfc_refusal;
#[cfg(verus_keep_ghost)]
use quic::refusal::refusal_code;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet};
#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
#[allow(unused_imports)]
use quic::header::SpecHeader;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_unprotect;
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid, rfc_reset_token, rfc_version_negotiation};
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::Level;

verus! {

// =====================================================================================================================
// The witness: a connection's life
// =====================================================================================================================

/// One thing a connection did. `at` and `rand` are positions in the history.
pub enum Act {
    /// A turn's clock read, `h[at]`: every one from the connection's birth to its end.
    Tick { at: int },
    /// The packet at offset `off` of the datagram `h[at]`, opened with key generation `gen`. `seen` acts had been done
    /// when its datagram was taken up: packet numbers are decoded against the largest of those.
    Opened { at: int, off: nat, gen: nat, seen: nat, p: SpecPlain },
    /// Packet `p`, which opens and whose payload or header is a connection error `code` (RFC 9000 §12.4).
    Refused { at: int, off: nat, gen: nat, seen: nat, p: SpecPlain, code: u64 },
    /// TLS is handed `data`, the next CRYPTO bytes of `level`, with the random bytes of `h[rand]`.
    Tls { level: Level, data: Seq<u8>, rand: int },
    /// HTTP/3 has read stream `id` up to `n` bytes, and to its end if `fin`.
    Read { id: u64, n: nat, fin: bool },
    /// The response to the request on stream `id` is written: from here on it is what we have to send there.
    Reply { id: u64 },
    /// Packet `pn` of `k` is found acknowledged by the packet just opened.
    Acked { k: PacketKind, pn: u64 },
    /// Packet `pn` of `k` is declared lost (RFC 9002 §6.1), by the round trip `est` of its path. Persistent congestion is judged by it, however
    /// late the controller takes the packet (RFC 9002 B.8). `mad`: the client's `max_ack_delay` then, which it is judged by too.
    Lost { k: PacketKind, pn: u64, est: SpecPathRtt, mad: u64 },
    /// The congestion controller takes packet `pn` of `k`, acknowledged or lost: it is no longer in flight. `grow`: the
    /// window may grow by it (RFC 9002 §7.8 forbids it when the window was not in use).
    Counted { k: PacketKind, pn: u64, grow: bool },
    /// The probe timeout of `k` expired (RFC 9002 §6.2).
    Pto { k: PacketKind },
    /// Persistent congestion on the path to `to` (RFC 9002 §7.6).
    Persist { to: Addr },
    /// The path to `to`, never validated, is forgotten to make room for another.
    Dropped { to: Addr },
    /// The connection goes on on the path to `to`, not on that of the packet just opened: no connection ID of the client's is left for that one,
    /// or it is too small for a QUIC packet (RFC 9000 §9.5, §14.2).
    Path { to: Addr },
    /// The datagram `h[at]`, with the key generation of each packet.
    Sent { at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat> },
    /// The datagram `h[at]` is the client's stateless reset (RFC 9000 §10.3.1).
    Reset { at: int },
    /// The connection's state is discarded (RFC 9000 §10), after the event before `h[at]`: a datagram `h[at]` finds it gone.
    Gone { at: int },
}

/// A connection: the Destination Connection ID of the client's first Initial, our transport parameters as TLS sends
/// them, the whole content of every stream we send on, the draw each connection ID was made of, by sequence number, the
/// address each draw of PATH_CHALLENGE data is for, and the acts in order.
pub struct Life {
    pub odcid: Seq<u8>,
    pub tp: Seq<u8>,
    pub out: Map<u64, Seq<u8>>,
    pub ids: vstd::imap::IMap<u64, (int, int)>,
    pub chals: vstd::imap::IMap<(int, int), Addr>,
    pub acts: Seq<Act>,
}

// =====================================================================================================================
// The account of a history
// =====================================================================================================================

/// Act `x`, after `a`.
pub open spec fn act_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    &&& a.len() == 0 ==> match x {
        // RFC 9000 §7.2, §14.1: a connection begins with a client's Initial, in a datagram of at least 1200 bytes; it is the
        // first packet of the datagram that opens (§12.2 has the others processed when one does not), and the datagram is
        // that connection's alone (§8.1): its first packet has the same connection ID. A server asked to stop begins none:
        // it ends when those it has are over
        Act::Opened { at, p, .. } => p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8 && dcid_of(ev_data(h[at])) == Some(p.dcid)
            && !stopped(h, at),
        Act::Refused { at, p, .. } => p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8 && dcid_of(ev_data(h[at])) == Some(p.dcid)
            && !stopped(h, at),
        _ => false,
    }
    &&& a.len() > 0 ==> !(a.last() is Gone)
    // what a packet's ACK frames decide is decided before anything else happens
    &&& x is Tick || x is Opened || x is Sent ==> settled(h, cfg, l, a) || ending(h, cfg, l, a) || shuts(h, cfg, l, a, x)
    &&& match x {
        Act::Tick { at } => 0 <= at < h.len() && h[at] is Clock,
        Act::Opened { at, off, gen, seen, p } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && opened_ok(h, cfg, l, a, at, off, gen, seen, p)
            && !keys_gone(h, cfg, l, a, p.kind),
        // one is enough: it ends the connection
        Act::Refused { at, off, gen, seen, p, code } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && still_up(h, cfg, l, a, x)
            && refused_ok(h, cfg, l, a, at, off, gen, seen, p, code) && !keys_gone(h, cfg, l, a, p.kind),
        Act::Tls { level, data, rand } => tls_ok(h, a, level, data, rand) && !level_over(h, cfg, l, a, level),
        Act::Read { id, n, fin } => id % 2 == 0 && read_ok(h, a, id, n, fin),
        Act::Reply { id } => owed_reply(h, cfg, a, id) is Some && !was_replied(a, id) && holds_owed(h, cfg, l, a, id) && may_reply(h, a, id),
        Act::Acked { k, pn } => find_pkt(pkts(h, a), k, pn) matches Some(y) && y.counts && outstanding(h, cfg, l, a, y) && fated(h, cfg, l, a, y)
            == Some(false),
        Act::Lost { k, pn, est, mad } => lost_ok(h, cfg, l, a, k, pn, est, mad),
        Act::Counted { k, pn, grow } => find_pkt(pkts(h, a), k, pn) matches Some(y) && takeable(h, cfg, l, a, y, grow) && (grow ==> is_acked(a, k, pn)
            && window_met(h, cfg, l, a, k, pn)),
        Act::Dropped { to } => drop_ok(h, cfg, l, a, to),
        Act::Path { to } => path_ok(h, cfg, l, a, to),
        Act::Pto { k } => (pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a)) && probe_let(h, cfg, l, a),
        Act::Persist { to } => lasts_anew(h, cfg, l, a, to),
        Act::Sent { at, ps, gens } => sent_allowed(h, cfg, l, a, at, ps, gens),
        Act::Reset { at } => this_turns(h, a, at) && (reset_ok(h, a, at) || reset_shut_ok(h, cfg, l, a, at)),
        Act::Gone { at } => gone_in(h, a, at) && gone_ok(h, cfg, l, a),
    }
}

/// No frame of the acts `a` had to end the connection, and none is the client's CONNECTION_CLOSE.
pub open spec fn quiet_before(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    &&& last_close(frames_in(h, a)) is None
    &&& closed_by_us(h, a) is None
    &&& unended(h, cfg, a)
}

/// No frame among them ends a connection (`act_ends`).
#[verifier::opaque]
pub open spec fn unended(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    forall|n: int| !#[trigger] act_ends(h, cfg, a, n)
}

/// What `act_ok` asks before a `Refused` act, of `ending`: nothing that came before the packet's datagram had to end the connection
/// (`closed_promptly`), no frame before the packet did, and the client had sent no CONNECTION_CLOSE (RFC 9000 §11.1: the error of the
/// packet is why the connection closes).
#[verifier::opaque]
pub open spec fn refused_live(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Refused ==> live_before(h, cfg, l, l.acts.take(i))
}

/// Of the acts `a` before it. (Opaque for the proofs that carry it from act to act.)
#[verifier::opaque]
pub open spec fn live_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    closed_promptly(h, cfg, l, a) && quiet_before(h, cfg, a)
}

/// The state goes before `h[at]`: after every datagram that `a` took, and in the turn the connection is in.
pub open spec fn gone_in(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    &&& 0 <= last_read(a) < at <= h.len()
    &&& forall|i: int, b: int| 0 <= i < a.len() && #[trigger] takes(a[i], b) ==> b < at
    &&& forall|b: int| last_read(a) < b < at ==> !(#[trigger] h[b] is Clock)
}

/// The last clock read of `a`, or the first datagram if there is none.
pub open spec fn last_read(a: Seq<Act>) -> int {
    match last_tick(a) {
        Some(t) => t,
        None => match a[0] {
            Act::Opened { at, .. } => at,
            Act::Refused { at, .. } => at,
            _ => 0,
        },
    }
}

/// The datagram `h[at]` came in the turn the connection is in, which after `a` its last clock read began; or, before its first one, the turn
/// that its first datagram came in: one turn may take several datagrams.
pub open spec fn this_turns(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    match last_tick(a) {
        Some(t) => tick_of(h, at) == t,
        None => a.len() > 0 ==> match a[0] {
            Act::Opened { at: b, .. } => b <= at && tick_of(h, at) == tick_of(h, b),
            Act::Refused { at: b, .. } => b <= at && tick_of(h, at) == tick_of(h, b),
            _ => false,
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Received
//# packets protected with 1-RTT keys MAY be stored and later decrypted
//# and used once the handshake is complete.
/// `p` is a 1-RTT packet of an earlier turn's datagram `h[at]`, kept until the handshake completed, which it did in this turn.
pub open spec fn held_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain) -> bool {
    p.kind is OneRtt && !hs_complete(h, cfg, l, before_tick(a)) && (last_tick(a) matches Some(t) && at < t)
}

/// The acts of the turns before the one the connection is in.
pub open spec fn before_tick(a: Seq<Act>) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 {
        a
    } else if a.last() is Tick {
        a.drop_last()
    } else {
        before_tick(a.drop_last())
    }
}

/// The history position an act takes from: each datagram belongs to one connection.
pub open spec fn takes(x: Act, at: int) -> bool {
    match x {
        Act::Opened { at: b, .. } => b == at,
        Act::Refused { at: b, .. } => b == at,
        Act::Reset { at: b } => b == at,
        Act::Sent { at: b, .. } => b == at,
        _ => false,
    }
}

/// The acts done before the clock read `h[at]`.
pub open spec fn until_tick(l: Life, at: int) -> Option<Seq<Act>> {
    if exists|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at }) {
        Some(l.acts.take(choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at })))
    } else {
        None
    }
}

/// The last clock read at or before `h[at]`.
pub open spec fn tick_of(h: Seq<Ev>, at: int) -> int
    decreases at,
{
    if at <= 0 {
        0
    } else if h[at] is Clock {
        at
    } else {
        tick_of(h, at - 1)
    }
}

/// Every clock read of a connection's life is there, once and in order.
pub open spec fn life_timed(h: Seq<Ev>, l: Life) -> bool {
    &&& l.acts.len() > 0
    &&& forall|i: int, j: int| 0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((
    #[trigger] l.acts[j]) matches Act::Tick { at: b } ==> at < b))
    &&& forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(l, at) is Some || (before_gone(l) matches Some(b)
        && b < at)
}

/// One connection's account: every act is right after those before it, every clock read of its life is there (`life_timed`), at
/// each of them the wait it ended was allowed, and no packet in error was taken once something had ended the connection
/// (`refused_live`: `still_up`, which `act_ok` asks, lets by a frame earlier in the packet's datagram).
pub open spec fn life_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& life_acted(h, cfg, l)
    &&& forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at)
        matches Some(a) ==> asleep_ok(h.take(at), cfg, l, a, until)))
}

/// The same of one connection among all of them, `ls`, whose first choices a draw may have matched (`asleep_ok_in`).
pub open spec fn life_ok_in(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life) -> bool {
    &&& life_acted(h, cfg, l)
    &&& forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at)
        matches Some(a) ==> asleep_ok_in(h.take(at), cfg, ls, l, a, until)))
}

/// What `life_ok` asks of the acts and the clock reads, waits apart.
pub open spec fn life_acted(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& refused_live(h, cfg, l)
    &&& life_timed(h, l)
    &&& tokens_ok(h, cfg, l)
    &&& ids_drawn_for(h, l)
    &&& goaways_ok(h, l)
    &&& forall|i: int| 0 <= i < l.acts.len() ==> act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

/// The position of the datagram that began the connection.
pub open spec fn born(l: Life) -> int {
    match l.acts[0] {
        Act::Opened { at, .. } => at,
        Act::Refused { at, .. } => at,
        _ => 0,
    }
}

/// The lives not over when `h[at]` is received; of those, the ones whose handshake is not complete.
pub open spec fn alive(h: Seq<Ev>, ls: Seq<Life>, at: int) -> Set<int> {
    vstd::set_lib::set_int_range(0, ls.len() as int).filter(
        |j: int| born(ls[j]) < at && !gone_by(ls[j], at),
    )
}

/// The connection's state was gone when `h[at]` came: earlier in the same turn counts too.
pub open spec fn gone_by(l: Life, at: int) -> bool {
    l.acts.len() > 0 && (l.acts.last() matches Act::Gone { at: g } && g <= at)
}

/// The last clock read of a life that is over, or its first datagram if it saw none.
pub open spec fn before_gone(l: Life) -> Option<int> {
    if l.acts.len() > 0 && l.acts.last() is Gone {
        match last_tick(l.acts) {
            Some(t) => Some(t),
            None => Some(born(l)),
        }
    } else {
        None
    }
}

pub open spec fn last_tick(a: Seq<Act>) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match a.last() {
            Act::Tick { at } => Some(at),
            _ => last_tick(a.drop_last()),
        }
    }
}

/// The first clock read after `h[at]`, or the history's end.
pub open spec fn next_clock(h: Seq<Ev>, at: int) -> int
    decreases h.len() - at,
{
    if at + 1 >= h.len() || h[at + 1] is Clock {
        at + 1
    } else {
        next_clock(h, at + 1)
    }
}

/// The acts done by the end of the turn that received `h[at]`.
pub open spec fn in_turn(h: Seq<Ev>, l: Life, at: int) -> Seq<Act> {
    match until_tick(l, next_clock(h, at)) {
        Some(a) => a,
        None => l.acts,
    }
}

/// The datagram `h[at]` opens a connection: a client Initial that names no connection of ours and opens with the keys
/// its connection ID gives. An ID that a connection there drew, whether it told its client yet or not, is that connection's.
pub open spec fn opens_conn(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let d = ev_data(h[at]);
    &&& d.len() >= MIN_INITIAL_DATAGRAM
    &&& dcid_of(d) matches Some(c) && c.len() >= 8 && {
        &&& forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, c)
        &&& forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> !issued_id(h, ls[j], c)
        &&& rfc_unprotect(d, seq![Some(rfc_initial_keys(c)), None, None], seq![None, None, None]) matches Ok((Some(p), _))
            && p.kind is Initial
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.2
//# When an Initial packet is sent by a client that has not previously
//# received an Initial or Retry packet from the server, the client
//# populates the Destination Connection ID field with an unpredictable
//# value.
/// The datagram `h[at]` goes to the ID that the client of a connection still there chose first. An Initial to it is most likely that
/// client's own, sent again and late: a server that remembers the ID after the Initial keys are gone (`names_first`) begins no second
/// connection for it, and one that forgot it may.
pub open spec fn remembered(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    exists|j: int| #[trigger] alive(h, ls, at).contains(j) && dcid_of(ev_data(h[at])) == Some(ls[j].odcid)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# Endpoints MAY skip this check if any
//# packet from a datagram is successfully processed.  However, the
//# comparison MUST be performed when the first packet in an incoming
//# datagram either cannot be associated with a connection or cannot be
//# decrypted.
/// Some connection, not only the one a reset would end, decrypted a packet of the datagram `h[at]`: it was processed, or it broke the protocol.
pub open spec fn opened_by_one(ls: Seq<Life>, at: int) -> bool {
    exists|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && match ls[j].acts[i] {
        Act::Opened { at: n, .. } => n == at,
        Act::Refused { at: n, .. } => n == at,
        _ => false,
    }
}

/// The unsupported-version datagram `h[at]` names no connection of ours.
pub open spec fn names_none(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    rfc_header(ev_data(h[at]), quic::cid::LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { dcid, .. })
        && forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, dcid)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# However, endpoints MUST treat any packet ending in a
//# valid stateless reset token as a Stateless Reset, as other QUIC
//# versions might allow the use of a long header.
/// The datagram `h[at]` ends in a reset token that the client of a connection there gave it, for an ID in use (`is_reset_to`): it is a
/// Stateless Reset, whatever its header, and nothing answers it.
pub open spec fn ends_in_token(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    exists|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) && reset_ok(h, ls[j].acts.take(m), at)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// The datagram `h[at]` ends in a token of the address it came from (`ends_in_token`, the ID sent to there), and a connection that was given
/// it has ended by that datagram: the datagram reset it, or it was over already (`over_by`). The datagram is then a Stateless Reset that was
/// acted on (§10.3), and its packets need not be read: `received_ok` and `born_turn_heard` ask neither that they are opened nor that one in
/// error ends a connection. A token that ends no connection excuses nothing here.
pub open spec fn ends_in_ended_token(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    exists|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) && is_reset_to(
        h,
        ls[j].acts.take(m),
        ev_data(h[at]),
        ev_peer(h[at]),
    ) && (over_by(h, cfg, ls[j], in_turn(h, ls[j], at), at) || exists|i: int| 0 <= i < ls[j].acts.len() && #[trigger] ls[j].acts[i] == (
    Act::Reset { at }))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// Frame `f` of act `n` of `l`: before `h[at]` came its client gave the token that ends that datagram, with an ID that the server had by then
/// sent to at the address `h[at]` came from.
pub open spec fn token_given_at(h: Seq<Ev>, l: Life, at: int, n: int, f: int) -> bool {
    let d = ev_data(h[at]);
    0 <= n < l.acts.len() && (l.acts[n] matches Act::Opened { at: b, p, .. } && b < at && 0 <= f < p.frames.len() && (p.frames[f] matches
        SpecFrame::NewConnectionId { cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && exists|m: int| 0 <= m < l.acts.len()
        && before(l.acts[m], at) && #[trigger] sent_with(h, l.acts[m], cid, ev_peer(h[at]))))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The same stateless reset token MUST NOT be used for multiple
//# connection IDs.
/// Another life than `j`, there or gone, was given the token that ends `h[at]` for an ID of that address: the client broke that rule, and
/// which of the two the datagram is for cannot be told.
pub open spec fn given_to_another(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int) -> bool {
    exists|i: int, n: int, f: int| 0 <= i < ls.len() && i != j && #[trigger] token_given_at(h, ls[i], at, n, f)
}

/// The first `m` acts of life `l` are those it had when `h[at]` came: each is of an event before it, and no clock read of before it, nor datagram
/// sent before it, comes later. (A packet that was kept for its keys may be processed later, though its datagram came before.)
pub open spec fn had_by(l: Life, at: int, m: int) -> bool {
    &&& 0 <= m <= l.acts.len()
    &&& forall|i: int| 0 <= i < m ==> before(#[trigger] l.acts[i], at) || l.acts[i] is Tls
    &&& forall|i: int| m <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) is Tick || l.acts[i] is Sent ==> !before(l.acts[i], at))
}

/// The first `m` acts of `l` are all that it had done when `h[at]` came: each is of an event before it (or says of none), and the next one
/// is not. There is one such `m` (the longest of `had_by`), so what it had is neither what it had at its turn's clock read nor any choice of the
/// statement's.
pub open spec fn had_all_by(l: Life, at: int, m: int) -> bool {
    &&& 0 <= m <= l.acts.len()
    &&& forall|i: int| 0 <= i < m ==> before(#[trigger] l.acts[i], at) || l.acts[i] is Tls
    &&& m < l.acts.len() ==> !(before(l.acts[m], at) || l.acts[m] is Tls)
}

/// The datagram `h[at]` ends in a reset token that a connection there takes for one of its client's (`ends_in_token`); or in one that a
/// connection that was over (`was_over`) still had when it ended: of an ID it had sent to and not retired (`is_held_to`). RFC 9000
/// §10.3.1 has it a Stateless Reset, which nothing answers.
pub open spec fn ends_in_given(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    ends_in_token(h, ls, at) || exists|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) && held_to(
        h,
        ls[j].acts.take(m),
        ev_data(h[at]),
    ) && was_over(h, cfg, ls[j], m, at)
}

pub open spec fn held_to(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>) -> bool {
    exists|to: Addr| #[trigger] is_held_to(h, a, d, to)
}

/// Life `l` was over when `h[at]` came, after its first `m` acts: from there on it took in nothing, and sent nothing but its close (`over_since`), and
/// there is a reason why it was over (`end_known`).
#[verifier::opaque]
pub open spec fn was_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, at: int) -> bool {
    crate::over::over_since(l, m) && end_known(h, cfg, l, l.acts.take(m), at)
}

/// Life `l` was over when `h[at]` came, after acts it had by then, all of them among `b`.
#[verifier::opaque]
pub open spec fn over_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int) -> bool {
    exists|m: int| #[trigger] had_by(l, at, m) && m <= b.len() && was_over(h, cfg, l, m, at)
}

/// Life `l` was over when `h[at]` came, or became so within its turn: then nothing of the datagram, or no more of it, need be taken in. An endpoint
/// discards the state of a connection that timed out (RFC 9000 §10.1: "silently closed and its state is discarded"), and one that is closing or draining
/// need read nothing more of what comes (§10.2). `was_over` asks that nothing was taken in from there on and that there is a reason why.
#[verifier::opaque]
pub open spec fn over_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int) -> bool {
    over_by(h, cfg, l, b, at) || over_by(h, cfg, l, b, at + 1)
}

/// The turns in which a connection that has something to do may be passed over for others.
pub open spec fn stall_turns() -> nat {
    1024
}

/// How many turns of its own a connection may take to do `d`: each answers one request, reads at least 4096 bytes of what the
/// client may have sent, and sends a datagram, which holds one frame at least.
pub open spec fn rounds(cfg: SpecConfig, d: Duty) -> nat {
    match d {
        Duty::Read(..) | Duty::Fin(_) | Duty::Tls(..) => 1 + cfg.params@.initial_max_data as nat / 4096,
        Duty::Reply(_) | Duty::Reset(_) | Duty::Stop(_) | Duty::Retire(_) | Duty::NewId(_) | Duty::Echo(..) | Duty::StreamData(..) => 1
            + cfg.params@.initial_max_streams_bidi as nat,
        _ => 1,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.3
//# Stream multiplexing can have a significant effect on application
//# performance if resources allocated to streams are correctly
//# prioritized.
/// E: from its `m`-th clock read to its `n`-th the connection has `d` to do. Then the turns in between in which it could have done it
/// (`owes`: it could not have slept) are at most `stall_turns() * rounds(cfg, d)`, whatever the other connections do; turns
/// whose random pool was no use do not count. Which of the bytes owed goes first is the server's to choose, so for those what
/// is bounded is how long it sends none of them.
pub open spec fn moves(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty) -> bool {
    let c = clocks(h);
    0 <= m <= n < c.len() && (forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, ls[j], c[k], d)) && ((d is Stream || d is Crypto)
        ==> !sent_between(h, cfg, ls[j], c[m], c[n])) ==> chances(h, cfg, ls, j, m, n, d) <= stall_turns() * rounds(cfg, d)
}

/// The turns `m` to `n - 1` in which the connection owes `d`, with a random pool of use.
pub open spec fn chances(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty) -> nat
    decreases n - m,
{
    if n <= m {
        0
    } else {
        let c = clocks(h);
        chances(h, cfg, ls, j, m, n - 1, d) + if owes_at(h, cfg, ls[j], c[n - 1], d) && !(until_tick(ls[j], c[n - 1]) matches Some(a) && may_leave(
            h.take(c[n - 1]),
            ls,
            a,
            d,
        )) && forall|q: int| c[n - 1] <= q < c[n] ==> !#[trigger] unlucky(
            h,
            ls,
            q,
        ) {
            1nat
        } else {
            0
        }
    }
}

/// The connection sent some of the STREAM or CRYPTO bytes it owed between `h[x]` and `h[y]`.
pub open spec fn sent_between(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: int, y: int) -> bool {
    exists|i: int| 0 <= i < l.acts.len() && #[trigger] sent_owed(h, cfg, l, i) && x < l.acts[i]->Sent_at < y
}

/// Act `i` sent a byte of a stream or of a level's CRYPTO data, or a stream's end, that the connection still owed. Any other datagram
/// (a PING, an ACK, bytes the client has) brings what is owed no nearer.
pub open spec fn sent_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    l.acts[i] matches Act::Sent { at, ps, .. } && exists|n: int, d: Duty|
        0 <= n < frames_of(0, ev_peer(h[at]), ps).len() && #[trigger] pays(frames_of(0, ev_peer(h[at]), ps)[n], d) && debt(
            h,
            cfg,
            l,
            l.acts.take(i),
            None,
            d,
        )
}

/// The frame `x` carries the byte, or the end, that `d` is to send.
pub open spec fn pays(x: Fr, d: Duty) -> bool {
    match d {
        Duty::Stream(id, o) => covers(x, id, o),
        Duty::Crypto(k, o) => x.k == k && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len()),
        _ => false,
    }
}

/// The connection is there at the clock read `h[at]`, and has `d` to do.
pub open spec fn in_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, d: Duty) -> bool {
    until_tick(l, at) matches Some(a) && !(a.last() is Gone) && debt(h.take(at), cfg, l, a, Some(ev_now(h[at])), d)
}

/// The same, and can do it.
pub open spec fn owes_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, d: Duty) -> bool {
    until_tick(l, at) matches Some(a) && !(a.last() is Gone) && owes(h.take(at), cfg, l, a, Some(ev_now(h[at])), d)
}

/// The history has one clock: each read is the larger of the time read, before `CLOCK_END`, and the last one, and what a turn receives and
/// sends has its turn's time.
pub open spec fn clock_ok(h: Seq<Ev>, at: int) -> bool {
    match h[at] {
        Ev::Clock { read, now, .. } => {
            let last = ev_now(h[tick_of(h, at - 1)]);
            read < crate::io::CLOCK_END && now == if read > last { read } else { last }
        },
        Ev::Recv { now, .. } | Ev::Sent { now, .. } => h[tick_of(h, at)] is Clock && now == ev_now(h[tick_of(h, at)]),
        Ev::Start { .. } => at == 0,
        _ => true,
    }
}

/// T: every event of the history keeps to the one clock.
pub open spec fn one_clock(h: Seq<Ev>) -> bool {
    forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at)
}

/// The connection gives its client the reset token `x` with the connection ID `cid`: in its transport parameters, or in a
/// NEW_CONNECTION_ID frame.
pub open spec fn token_given(h: Seq<Ev>, l: Life, cid: Seq<u8>, x: Seq<u8>) -> bool {
    ||| rfc_transport_params(l.tp, false) matches Ok(t) && t.stateless_reset_token == Some(x) && t.initial_source_connection_id == Some(cid)
    ||| exists|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
        cid: c,
        reset_token,
        ..
    } && c == cid && reset_token == x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# A single static key can be used across all connections to the same
//# endpoint by generating the proof using a pseudorandom function that
//# takes a static key and the connection ID chosen by the endpoint (see
//# Section 5.1) as input.
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// Every reset token given is the one our static key gives its connection ID, so a server that kept nothing of the connection can still
/// reset it; and no ID is given twice, under two numbers. That two IDs' tokens differ is not said: they are 16 bytes of a pseudorandom
/// function, the scheme the RFC itself gives, and nothing proves of one that it never meets itself (docs/master-theorem.md).
pub open spec fn tokens_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& forall|cid: Seq<u8>, x: Seq<u8>| #[trigger] token_given(h, l, cid, x) ==> x == rfc_reset_token(cfg.reset_key, cid)
    &&& forall|m: u64, n: u64, c: Seq<u8>| #[trigger] id_given(h, l, m, c) && #[trigger] id_given(h, l, n, c) ==> m == n
}

/// The connection gives its client the connection ID `c` as its `seq`th: the one of its transport parameters (0), or in a
/// NEW_CONNECTION_ID frame.
pub open spec fn id_given(h: Seq<Ev>, l: Life, seq: u64, c: Seq<u8>) -> bool {
    ||| seq == 0 && (rfc_transport_params(l.tp, false) matches Ok(t) && t.initial_source_connection_id == Some(c))
    ||| exists|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
        seq: q,
        cid,
        ..
    } && q == seq && cid == c)
}

/// `c` is a connection ID made of the bytes of a draw at `x` (the `Rand` event and the offset in it), or, where those were in use
/// already, of spare ones of the same pool. So bytes that are no spare make one ID in all (`rand_apart`).
pub open spec fn id_made_at(h: Seq<Ev>, c: Seq<u8>, x: (int, int)) -> bool {
    exists|o: int| #[trigger] drawn_at(h, h.len() as int, Use::Id, c, x.0, o) && (o == x.1 || spare_for(x.1, o))
}

/// The spare bytes at offset `o` of a draw are of the pool that offset `x` is in.
pub open spec fn spare_for(x: int, o: int) -> bool {
    let z = if x >= crate::io::RAND_POOL { crate::io::RAND_POOL as int } else { 0 };
    exists|c: int| N_RANGES <= c < n_cands() && o == z + #[trigger] cand_off(c)
}

/// Every connection ID given has a place in a draw of its own: `l.ids` says which.
pub open spec fn ids_drawn_for(h: Seq<Ev>, l: Life) -> bool {
    &&& forall|seq: u64, c: Seq<u8>| #[trigger] id_given(h, l, seq, c) ==> l.ids.contains_key(seq) && id_made_at(h, c, l.ids[seq])
    &&& forall|m: u64, n: u64| m != n && #[trigger] l.ids.contains_key(m) && #[trigger] l.ids.contains_key(n) ==> l.ids[m] != l.ids[n]
}

/// No connection ID in use of one is an ID in use of the other while both live.
pub open spec fn ids_apart(h: Seq<Ev>, cfg: SpecConfig, x: Life, y: Life) -> bool {
    !(x.acts.last() is Gone) && !(y.acts.last() is Gone) ==> forall|c: Seq<u8>| #[trigger] in_use(h, cfg, x, x.acts, c) ==> !in_use(
        h,
        cfg,
        y,
        y.acts,
        c,
    )
}

/// The two connections never give TLS the same random draw, nor their clients the same challenge data or a connection ID made at
/// the same place of a draw.
pub open spec fn rand_apart(x: Life, y: Life) -> bool {
    &&& x.chals.dom().disjoint(y.chals.dom())
    &&& forall|m: u64, n: u64| #[trigger] x.ids.contains_key(m) && #[trigger] y.ids.contains_key(n) ==> x.ids[m] != y.ids[n]
    &&& tls_apart(x, y)
}

pub open spec fn tls_apart(x: Life, y: Life) -> bool {
    forall|i: int, j: int| #![trigger x.acts[i], y.acts[j]]
        0 <= i < x.acts.len() && 0 <= j < y.acts.len() ==> (x.acts[i] matches Act::Tls { rand: p, .. } ==> (y.acts[j] matches Act::Tls {
            rand: q,
            ..
        } ==> p != q))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.1
//# This value MUST NOT be equal to the Destination
//# Connection ID field of the packet sent by the client.
/// The datagram `h[at]` is the Retry (RFC 9000 §8.1.2, §17.2.5) to the client Initial `h[at - 1]`, which names no
/// connection of ours and carries no token of ours (`retry_made`).
pub open spec fn retry_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    retry_made(h, cfg, at) && forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at - 1, dcid_retried(h, at))
}

/// The connection ID that the client Initial answered by the Retry `h[at]` went to.
pub open spec fn dcid_retried(h: Seq<Ev>, at: int) -> Seq<u8> {
    initial_of(ev_data(h[at - 1]))->Some_0.0
}

/// The datagram `h[at]` is a Retry to the client Initial `h[at - 1]`: back to the address it came from, a connection ID of its
/// turn's draw, so that no Retry and no connection of another turn has it but by chance, a token only that address can use, and no more bytes than came (RFC 9000 §8.1).
pub open spec fn retry_made(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    let d = ev_data(h[at - 1]);
    let from = ev_peer(h[at - 1]);
    let e = (retry_stamp(ev_now(h[at])) + retry_ttl_us()) as u64;
    &&& at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == from && ev_data(h[at]).len() <= d.len()
    &&& d.len() >= MIN_INITIAL_DATAGRAM && token_in(h, cfg, at - 1) is NotOurs
    &&& initial_of(d) matches Some((dcid, scid, _)) && exists|c: Seq<u8>| #[trigger] drawn_now(h, at, Use::Id, c) && c != dcid && ev_data(h[at])
        == rfc_retry_packet(scid, c, retry_token(cfg.retry_key, e, from.b@, dcid), dcid)
}

/// Every datagram received was taken up: by the connection it names, by a new one if it opens one and the server has
/// room (`MAX_CONNS`, `RETRY_THRESHOLD`; RFC 9000 §5.2.2 lets a server refuse) and it does not carry a token of ours that
/// expired or was another address's (§8.1.2) and is no late one to a connection there (`remembered`), or by a Retry. A server asked
/// to stop takes no new one.
pub open spec fn received_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let from = ev_peer(h[at]);
    ||| unlucky_turn(h, ls, at)
    ||| {
        &&& forall|j: int| 0 <= j < ls.len() ==> (until_tick(#[trigger] ls[j], tick_of(h, at)) matches Some(a) ==> gone_by(ls[j], at) || !takes_from(
            h,
            a,
            from,
        ) || {
            let a1 = a.push(Act::Tick { at: tick_of(h, at) });
            //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
            //# However, endpoints MUST treat any packet ending in a
            //# valid stateless reset token as a Stateless Reset, as other QUIC
            //# versions might allow the use of a long header.
            &&& ends_in_ended_token(h, cfg, ls, at) || {
                &&& all_opened(h, cfg, ls[j], a1, in_turn(h, ls[j], at), at)
                &&& errors_seen(h, cfg, ls[j], a1, in_turn(h, ls[j], at), at)
            }
            //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
            //# Endpoints MAY skip this check if any packet from a datagram is
            //# successfully processed.
            //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
            //# The same stateless reset token MUST NOT be used for multiple
            //# connection IDs.
            &&& reset_seen(h, cfg, ls[j], in_turn(h, ls[j], at), at) || opened_by_one(ls, at) || given_to_another(h, ls, at, j)
        })
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
        //# The receiver of coalesced QUIC packets MUST
        //# individually process each QUIC packet and separately acknowledge
        //# them, as if they were received as the payload of different UDP
        //# datagrams.
        // the datagram a connection begins with: its other packets too
        &&& forall|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(#[trigger] ls[j]) == at ==> {
            &&& all_opened(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
            &&& errors_seen(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-6.1
        //# If the version selected by the client is not acceptable to the
        //# server, the server responds with a Version Negotiation packet; see
        //# Section 17.2.1.
        &&& names_none(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) ==> (rfc_version_negotiation(ev_data(h[at])) matches Some(v) ==> at + 1 < h.len() && (h[at
            + 1] matches Ev::Sent { to, bytes, .. } && to == from && bytes == v))
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
        //# An endpoint that receives packets that it cannot process sends a
        //# packet in the following layout (see Section 1.3):
        &&& rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> ((forall|j: int| #![trigger ls[j]]
            alive(h, ls, at).contains(j) ==> !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(h, ls[j], c)) && !ends_in_given(h, cfg, ls, at) ==> at + 1 < h.len() && h[at + 1] is Sent
            && stateless_reset(h, cfg, ls, at + 1))
        &&& opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) ==> client_met(h, cfg, ls, at)
    }
}

/// The turn of `h[at]` drew too few fresh connection IDs before it came.
pub open spec fn unlucky_turn(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    exists|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r)
}

/// A connection began with the datagram `h[at]`.
pub open spec fn begins_at(ls: Seq<Life>, at: int) -> bool {
    exists|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(#[trigger] ls[j]) == at
}

/// The datagram `h[at]`, which opens a connection, was taken by a new one or answered with a Retry, or the server had a reason not to: it was
/// asked to stop, the datagram is a late one to a connection there, its token is one of ours that expired or was another address's (RFC 9000
/// §8.1.2), or there is no room (§5.2.2).
pub open spec fn client_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    ||| begins_at(ls, at)
    ||| at + 1 < h.len() && h[at + 1] is Sent && retry_ok(h, cfg, ls, at + 1)
    ||| stopped(h, at)
    ||| remembered(h, ls, at)
    ||| token_in(h, cfg, at) is Stale
    ||| crowded(h, cfg, ls, at)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-21.6
//# QUIC deployments SHOULD provide mitigations for the Slowloris
//# attacks, such as increasing the maximum number of clients the server
//# will allow, limiting the number of connections a single IP address is
//# allowed to make, imposing restrictions on the minimum transfer speed
//# a connection is allowed to have, and restricting the length of time
//# an endpoint is allowed to stay connected.
/// As many connections are there as the server keeps, or as many handshakes are in progress as it lets be before it refuses. Senders that
/// never showed their address to be theirs do not make it so: at most `retry_hs_at()` (8) of those counted are not `shown`, for from there on the
/// server answers an Initial without a token by a Retry (RFC 9000 §8.1.2). Without this, 64 datagrams with forged source addresses would excuse a server
/// that meets no client at all (docs/rca/2026-12-26-crowded-by-strangers.md).
pub open spec fn crowded(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let met = alive(h, ls, at).filter(|j: int| shown(h, cfg, ls[j], at));
    ||| alive(h, ls, at).len() >= quic::route::MAX_CONNS && met.len() + quic::api_spec::p10a::retry_hs_at() >= quic::route::MAX_CONNS
    ||| unfinished(h, ls, at).len() >= RETRY_THRESHOLD && unfinished(h, ls, at).intersect(met).len() + quic::api_spec::p10a::retry_hs_at() >= RETRY_THRESHOLD
}

/// The client of `l` was more than a sender of one datagram when `h[at]` came: it began with a token of ours for its address (RFC 9000 §8.1.2), or
/// TLS had verified its Finished.
pub open spec fn shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    token_in(h, cfg, born(l)) is Valid || exists|n: int| 0 <= n <= l.acts.len() && done_before(l.acts, n, at) && #[trigger] tls_over(h, cfg, l, l.acts.take(n))
}

/// By the acts `a` TLS has answered that the handshake is complete, whatever became of it since. That it failed is not enough: a forged address
/// can send a ClientHello that the server refuses.
pub open spec fn tls_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    tls(h, cfg, l, a).1.contains(tls::flight::SpecTlsEvent::Complete)
}

/// The first `n` acts of `a` are of what came before `h[at]`.
pub open spec fn done_before(a: Seq<Act>, n: int, at: int) -> bool {
    forall|i: int| 0 <= i < n && !((#[trigger] a[i]) is Sent) && !(a[i] is Reset) ==> before(a[i], at)
}

/// The client was told that the handshake is complete.
pub open spec fn told_done(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is HandshakeDone
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a HANDSHAKE_DONE
//# frame as soon as the handshake is complete.
/// The connections there when `h[at]` is received whose client had no HANDSHAKE_DONE by the last clock read: the handshakes in progress.
/// Not those whose client's Finished came, which may be at once an error: bytes beside it end the connection (RFC 9001 §4.1.3) and leave the
/// handshake where it was, for as long as the closed connection is kept. An open one that holds HANDSHAKE_DONE back owes it (`Duty::Done`).
pub open spec fn unfinished(h: Seq<Ev>, ls: Seq<Life>, at: int) -> Set<int> {
    alive(h, ls, at).filter(|j: int| !(until_tick(ls[j], tick_of(h, at)) matches Some(a) && told_done(h, a)))
}

/// The client whose datagram `h[at]` opens a connection was met (`client_met`), as `received_ok` asks, but that a server may leave the datagram if it
/// ends in the reset token of a connection there, one that is over included (`ends_in_given`).
#[verifier::opaque]
pub open spec fn begun_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) && !unlucky_turn(h, ls, at) ==> client_met(h, cfg, ls, at)
}

/// The datagram `h[at]` was answered as `received_ok` asks of one that no connection takes, but that a server may leave it if it ends in
/// the reset token of a connection there, one that is over included (`ends_in_given`). An unsupported version gets its Version Negotiation packet, whatever connection
/// IDs the datagram has (RFC 9000 §6.1); a packet for a connection ID that is none of ours, a Stateless Reset (§10.3).
#[verifier::opaque]
pub open spec fn answered_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    !ends_in_given(h, cfg, ls, at) ==> {
        &&& rfc_version_negotiation(ev_data(h[at])) matches Some(v) ==> at + 1 < h.len() && (h[at + 1] matches Ev::Sent { to, bytes, .. } && to
            == ev_peer(h[at]) && bytes == v)
        &&& rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> ((forall|j: int| #![trigger ls[j]]
            alive(h, ls, at).contains(j) ==> !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(h, ls[j], c)) ==> at + 1 < h.len()
            && h[at + 1] is Sent && stateless_reset(h, cfg, ls, at + 1))
    }
}

/// The datagram `h[at]` is the Stateless Reset (RFC 9000 §10.3) to `h[at - 1]`, whose connection ID no connection there has
/// issued, retired ones included: back to the address it came from, for that ID, shorter than what came, and its
/// unpredictable bits are the TLS bytes its turn drew for its work (`work_pool`), which nothing else takes (`resets_apart`).
pub open spec fn stateless_reset(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let d = ev_data(h[at - 1]);
    &&& reset_answers(h, cfg, at)
    &&& forall|j: int| #![trigger ls[j]] alive(h, ls, at - 1).contains(j) ==> !issued_to(
        h,
        acts_before(ls[j], at - 1),
        rfc_reset_dcid(d)->Some_0,
    )
}

/// The acts of `l` that rest on nothing from `h[at]` on.
pub open spec fn acts_before(l: Life, at: int) -> Seq<Act> {
    l.acts.filter(|x: Act| before(x, at))
}

pub open spec fn reset_answers(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    &&& at > 1 && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1])
    &&& exists|pool: Seq<u8>| #[trigger] work_pool(h.take(at - 1), pool) && rfc_reset_answer(cfg.reset_key, ev_data(h[at - 1]), tls_part(pool))
        == Some(ev_data(h[at]))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2.2
//# If a server refuses to accept a new connection, it SHOULD send an
//# Initial packet containing a CONNECTION_CLOSE frame with error code
//# CONNECTION_REFUSED.
/// The datagram `h[at]` is the close that refuses the client Initial `h[at - 1]`: back to the address it came from, the
/// bytes `rfc_refusal` gives for its connection IDs (INVALID_TOKEN if it carries a token of ours that expired or was
/// another address's, RFC 9000 §8.1.2, CONNECTION_REFUSED else), and no more of them than came (§8.1). And the server has
/// a reason: that token, a stop, or no room (`crowded`). Nothing else refuses with a close.
#[verifier::opaque]
pub open spec fn close_made(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    &&& close_bytes(h, cfg, at)
    &&& token_in(h, cfg, at - 1) is Stale || stopped(h, at - 1) || crowded(h, cfg, ls, at - 1)
}

/// `close_made` without its reason: the packet.
#[verifier::opaque]
pub open spec fn close_bytes(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    let d = ev_data(h[at - 1]);
    &&& at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1]) && ev_data(h[at]).len() <= d.len()
    &&& d.len() >= MIN_INITIAL_DATAGRAM
    &&& initial_of(d) matches Some((dcid, scid, _)) && dcid.len() <= 20 && scid.len() <= 20 && ev_data(h[at]) == rfc_refusal(
        dcid,
        scid,
        refusal_code(token_in(h, cfg, at - 1) is Stale),
    )
}

/// A Retry packet is no refusing close: its first byte says so.
pub proof fn lemma_retry_no_close(h: Seq<Ev>, cfg: SpecConfig, at: int, scid: Seq<u8>, c: Seq<u8>, t: Seq<u8>, dcid: Seq<u8>)
    requires
        ev_data(h[at]) == rfc_retry_packet(scid, c, t, dcid),
    ensures
        !close_bytes(h, cfg, at),
{
    reveal(close_bytes);
    let x = ev_data(h[at]);
    assert(x[0] == 0xf0u8);
    let d = ev_data(h[at - 1]);
    if let Some((od, sc, _)) = initial_of(d) {
        let code = refusal_code(token_in(h, cfg, at - 1) is Stale);
        if od.len() <= 20 && sc.len() <= 20 {
            crate::refusal::lemma_rfc_refusal_first(od, sc, code);
            assert(x != rfc_refusal(od, sc, code)) by {
                assert(0xf0u8 & 0xf0u8 != 0xc0u8) by (bit_vector);
            }
        }
    }
}

/// Every datagram sent is some connection's, or answers a datagram of an unknown version (RFC 9000 §6.1), or is a Retry or a
/// refusing close to an Initial for no ID that a connection there gave its client, or a Stateless Reset.
pub open spec fn sent_for(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    ||| sent_by_life(ls, at)
    ||| versions_told(h, at)
    ||| retry_made(h, cfg, at) && forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], at - 1, dcid_retried(h, at))
    ||| close_made(h, cfg, ls, at) && forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], at - 1, dcid_retried(h, at))
    ||| stateless_reset(h, cfg, ls, at)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
//# In QUIC version 1, this value MUST NOT exceed 20 bytes.
/// The connection ID that the Retry `h[at]` gives the client names no connection there. No sentence of an RFC asks this of a server by
/// itself; it follows from two: the client has to send its next Initial to that ID (RFC 9000 §17.2.5.1), and a packet to an ID of an
/// existing connection is that one's (§5.2), so the client could not connect. A server meets it by looking the ID up (`retry_sent`).
/// An ID has at most 20 bytes; the length byte of a longer `c` would be another ID's.
pub open spec fn retry_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    forall|c: Seq<u8>, t: Seq<u8>, j: int| #![trigger rfc_retry_packet(scid, c, t, dcid), ls[j]]
        c.len() <= 20 && ev_data(h[at]) == rfc_retry_packet(scid, c, t, dcid) && 0 <= j < ls.len() ==> !names(h, cfg, ls[j], at - 1, c)
}

/// Nor does it name what the same turn gives elsewhere: the ID of the Retry `h[at]` is not in another Retry of its turn, and no
/// connection that begins in the turn drew it. `retry_made` has it of the turn's draw, so other turns have it by chance only.
#[verifier::opaque]
pub open spec fn retry_once(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    forall|c: Seq<u8>| #[trigger] retry_gives(h, at, c) ==> {
        &&& forall|b: int| 0 < b < at && tick_of(h, b) == tick_of(h, at) && h[b] is Sent && !sent_by_life(ls, b) ==> !#[trigger] retry_gives(h, b, c)
        &&& forall|j: int| 0 <= j < ls.len() && tick_of(h, born(#[trigger] ls[j])) == tick_of(h, at) ==> !issued_id(h, ls[j], c)
    }
}

/// The datagram `h[at]` is a Retry to the one before it that gives the ID `c`.
pub open spec fn retry_gives(h: Seq<Ev>, at: int, c: Seq<u8>) -> bool {
    initial_of(ev_data(h[at - 1])) matches Some((dcid, scid, _)) && exists|t: Seq<u8>| ev_data(h[at]) == #[trigger] rfc_retry_packet(scid, c, t, dcid)
}

/// And if only a Retry explains it, the Initial's connection ID is no connection's first either: with `sent_for`, that is `retry_ok`; nor
/// is the one it gives another's.
pub open spec fn retry_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    ||| sent_by_life(ls, at)
    ||| versions_told(h, at)
    ||| (forall|j: int| 0 <= j < ls.len() ==> !names_first(h, cfg, #[trigger] ls[j], at - 1, dcid_retried(h, at))) && retry_apart(h, cfg, ls, at) && retry_once(h, ls, at)
    ||| close_made(h, cfg, ls, at)
    ||| stateless_reset(h, cfg, ls, at)
}

/// The datagram `h[at]` is one a connection sent.
pub open spec fn sent_by_life(ls: Seq<Life>, at: int) -> bool {
    exists|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && takes(ls[j].acts[i], at)
}

/// The datagram `h[at]` is the Version Negotiation packet that the one before it asks for (RFC 9000 §6.1).
pub open spec fn versions_told(h: Seq<Ev>, at: int) -> bool {
    at > 0 && h[at - 1] is Recv && ev_peer(h[at - 1]) == ev_peer(h[at]) && rfc_version_negotiation(ev_data(h[at - 1])) == Some(ev_data(h[at]))
}

/// The history begins with the server's start.
pub open spec fn begins_with(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    h.len() > 0 && h[0] == (Ev::Start { cfg })
}

/// Each datagram is one connection's.
pub open spec fn owned_once(ls: Seq<Life>) -> bool {
    forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
        0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && takes(ls[j].acts[i], at) && takes(
            ls[k].acts[m],
            at,
        ) ==> j == k
}

/// No draw is two connections'.
pub open spec fn draws_apart(ls: Seq<Life>) -> bool {
    forall|j: int, k: int| 0 <= j < k < ls.len() ==> rand_apart(#[trigger] ls[j], #[trigger] ls[k])
}

/// The Stateless Reset `h[at]` has its unpredictable bits from the draw `h[q]`.
pub open spec fn reset_drew(h: Seq<Ev>, cfg: SpecConfig, at: int, q: int) -> bool {
    exists|pool: Seq<u8>| at > 1 && #[trigger] half_at(h.take(at - 1), q, false, pool) && rfc_reset_answer(cfg.reset_key, ev_data(h[at - 1]), tls_part(
        pool,
    )) == Some(ev_data(h[at]))
}

/// A draw that a Stateless Reset shows bytes of was given to no call of TLS: neither the bits of the reset nor the ServerHello's random
/// tell anything of the other (RFC 9000 §10.3, RFC 8446 §4.1.3).
pub open spec fn resets_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int, q: int, j: int, i: int| #![trigger reset_drew(h, cfg, at, q), ls[j].acts[i]]
        0 <= at < h.len() && h[at] is Sent && !sent_by_life(ls, at) && reset_drew(h, cfg, at, q) && 0 <= j < ls.len() && 0 <= i
            < ls[j].acts.len() ==> (ls[j].acts[i] matches Act::Tls { rand, .. } ==> rand != q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# A QUIC endpoint MUST NOT reuse a packet number within the same packet
//# number space in one connection.
/// B3: the packets of each kind that the connection sent have rising numbers. `packet_allowed` asks it of each packet, so a life that is
/// `life_ok` has it (`critic::numbers`).
pub open spec fn numbers_rise(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int, j: int| 0 <= i < j < pkts(h, l.acts).len() && (#[trigger] pkts(h, l.acts)[i]).k == (#[trigger] pkts(h, l.acts)[j]).k ==> pkts(
        h, l.acts)[i].pn < pkts(h, l.acts)[j].pn
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// A1: what HTTP/3 has read of each stream is the first bytes, in order, that the STREAM frames of the packets opened before carry, and
/// an end only a FIN's. `act_ok` asks it of each read, so a life that is `life_ok` has it (`critic::reads`).
pub open spec fn reads_heard(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(
        h, l.acts.take(i), id, n, fin))
}

/// A3: each response written is the one owed to the bytes read before, which allow one (`unspoilt`), once, and every STREAM frame sent is a piece of what its stream
/// holds (`stream_said`), its FIN at the end of that. `act_ok` asks it of each, so a life that is `life_ok` has it (`critic::owed`).
pub open spec fn replies_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> says_owed(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

pub open spec fn says_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    match x {
        Act::Reply { id } => id % 4 == 0 && !was_replied(a, id) && holds_owed(h, cfg, l, a, id) && unspoilt(h, a, id),
        Act::Sent { ps, .. } => forall|i: int, j: int|
            0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> stream_said(h, cfg, l, a, #[trigger] ps[i].frames[j]),
        _ => true,
    }
}

/// C4: the transport parameters TLS sends are the configuration's, with this connection's IDs, the source ID the one that each long
/// header the life sent carries. `packet_allowed` asks it of each, so a life that is `life_ok` has it (`critic::sourced`).
pub open spec fn params_told(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int, k: int| #![trigger l.acts[i]->Sent_ps[k]]
        0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= k < l.acts[i]->Sent_ps.len() ==> l.acts[i]->Sent_ps[k].kind is OneRtt || tp_ok(
            h, cfg, l, l.acts[i]->Sent_ps[k].scid)
}

/// C1: every call of TLS gives it the next CRYPTO bytes of a level it had not left, as the packets taken carried them: all in order,
/// each once (`tls_ok`). `act_ok` asks it of each, so a life that is `life_ok` has it (`critic::spoken`).
pub open spec fn crypto_given(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> gives_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

pub open spec fn gives_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Tls { level, data, rand } ==> tls_ok(h, a, level, data, rand) && !level_over(h, cfg, l, a, level)
}

/// C3: every CRYPTO frame sent is, at its offset, a piece of the messages TLS had answered with at its packet's level. `act_ok` asks
/// it of each, so a life that is `life_ok` has it (`critic::spoken`).
pub open spec fn crypto_said(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> speaks_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

pub open spec fn speaks_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { ps, .. } ==> forall|k: int, j: int|
        0 <= k < ps.len() && 0 <= j < ps[k].frames.len() ==> crypto_piece(tls(h, cfg, l, a).1, ps[k].kind, #[trigger] ps[k].frames[j])
}

pub open spec fn crypto_piece(ev: Seq<tls::flight::SpecTlsEvent>, k: PacketKind, f: SpecFrame) -> bool {
    f matches SpecFrame::Crypto { offset, data } ==> is_piece(data, tls_messages(ev, level_of(k)), offset)
}

/// One of `ps` has a CONNECTION_CLOSE.
pub open spec fn has_close(ps: Seq<SpecOutPacket>) -> bool {
    exists|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && #[trigger] ps[m].frames[x] is ConnectionClose
}

/// `ps` has nothing but CONNECTION_CLOSE.
pub open spec fn only_closes(ps: Seq<SpecOutPacket>) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> #[trigger] ps[m].frames[x] is ConnectionClose
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a CONNECTION_CLOSE
//# of type 0x1c when sending the frame in Initial or Handshake packets.
/// Two CONNECTION_CLOSE frames, in packets of kinds `j` and `k`, with one code; or one is an application's in a 1-RTT packet, and the
/// other stands for it below 1-RTT.
pub open spec fn same_close(j: PacketKind, f: SpecFrame, k: PacketKind, g: SpecFrame) -> bool {
    f matches SpecFrame::ConnectionClose { app: a, error_code: x, .. } && g matches SpecFrame::ConnectionClose { app: b, error_code: y, .. } && {
        ||| a == b && x == y
        ||| a && !b && j is OneRtt && !(k is OneRtt) && y == APPLICATION_ERROR
        ||| b && !a && k is OneRtt && !(j is OneRtt) && x == APPLICATION_ERROR
    }
}

/// `qs` has nothing but the close of `ps`.
pub open spec fn close_again(ps: Seq<SpecOutPacket>, qs: Seq<SpecOutPacket>) -> bool {
    &&& forall|n: int, y: int| 0 <= n < qs.len() && 0 <= y < qs[n].frames.len() ==> #[trigger] qs[n].frames[y] is ConnectionClose
    &&& forall|m: int, x: int, n: int, y: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && 0 <= n < qs.len() && 0 <= y < qs[n].frames.len()
        && #[trigger] ps[m].frames[x] is ConnectionClose ==> same_close(ps[m].kind, ps[m].frames[x], qs[n].kind, #[trigger] qs[n].frames[y])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# After sending a
//# CONNECTION_CLOSE frame, an endpoint immediately enters the closing
//# state; see Section 10.2.1.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# In the closing state, an endpoint retains only enough information to
//# generate a packet containing a CONNECTION_CLOSE frame and to identify
//# packets as belonging to the connection.
/// D3: once a datagram with a CONNECTION_CLOSE went out, every later one of the connection is that close again. `sent_allowed` asks it
/// of each datagram (`ending`).
pub open spec fn close_last(l: Life) -> bool {
    forall|i: int, j: int| #![trigger l.acts[i], l.acts[j]]
        0 <= i < j < l.acts.len() && l.acts[i] is Sent && l.acts[j] is Sent && has_close(l.acts[i]->Sent_ps) ==> close_again(
            l.acts[i]->Sent_ps,
            l.acts[j]->Sent_ps,
        )
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# The key and IV for the packet are computed as described in
//# Section 5.1.
/// B2: a datagram's bytes are its packets `ps`, none left out, each protected under the keys that the acts before it, `a`, give for its
/// level and generation, and they give them all; B5: none is of a level whose keys are discarded (`space_done`);
/// and B4: what `gen_ok` asks of the generation, that an update of ours waits for an acknowledgement too (`gens_led`). `sent_allowed` asks it of every datagram (`critic::sealed`).
pub open spec fn sealed_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& wired_ok(h, cfg, l, a, at, ps, gens)
    // B5
    &&& forall|j: int| 0 <= j < ps.len() ==> !space_done(h, cfg, l, a, (#[trigger] ps[j]).kind)
    // B4
    &&& gens_led(h, cfg, l, a, ps, gens)
}

/// The part of `sealed_ok` on the bytes alone: they are the packets `ps` under the keys of `gens`.
pub open spec fn wired_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& gens.len() == ps.len()
    &&& ev_data(h[at]) == wire(h, cfg, l, a, ps, gens)
    &&& forall|j: int| 0 <= j < ps.len() ==> keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) is Some
}

pub open spec fn dgrams_wired(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> wired_ok(h, cfg, l, l.acts.take(i), at, ps, gens))
}

pub open spec fn dgrams_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> sealed_ok(h, cfg, l, l.acts.take(i), at, ps, gens))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of encrypted packets with the same key
//# exceeds the confidentiality limit for the selected AEAD, the endpoint
//# MUST stop using those keys.
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// D4, in part: when a datagram of the packets `ps` goes out, each key it uses may seal one packet more, and a 1-RTT packet in it has a
/// packet number left. Packets are counted, not numbers.
/// `sent_allowed` asks it of every datagram (`critic::room`).
pub open spec fn room_for(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> {
        &&& sealed(a, (#[trigger] ps[j]).kind, gens[j]) < conf_limit()
        &&& ps[j].kind is OneRtt ==> count_of(pkts(h, a), PacketKind::OneRtt) < PN_MAX
    }
}

pub open spec fn room_kept(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { ps, gens, .. } ==> room_for(h, l.acts.take(i), ps, gens))
}

/// Act `x` after `a` decides what became of a packet in flight that was sent and not decided yet, acknowledged only if an ACK frame that
/// was received names it; or takes for the congestion controller a packet decided and not taken yet.
pub open spec fn decides_new(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    match x {
        Act::Acked { k, pn } => (find_pkt(pkts(h, a), k, pn) matches Some(y) && y.counts) && !is_acked(a, k, pn) && !is_lost(a, k, pn) && ack_got(h, a, k, pn),
        Act::Lost { k, pn, .. } => (find_pkt(pkts(h, a), k, pn) matches Some(y) && y.counts) && !is_acked(a, k, pn) && !is_lost(a, k, pn),
        Act::Counted { k, pn, .. } => (is_acked(a, k, pn) || is_lost(a, k, pn)) && !is_counted(a, k, pn),
        _ => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# *  The packet is unacknowledged, in flight, and was sent prior to an
//#    acknowledged packet.
/// B7 and B8, in part: every packet was sent before it was acknowledged or lost, became one of them once, and counted for the window once
/// at most, after that; and no packet is acknowledged that no ACK frame received before names. `act_ok` asks it of each act
/// (`critic::decided`); which of these frames it was, and why a packet was lost, it asks besides.
pub open spec fn decided_once(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> decides_new(h, l.acts.take(i), #[trigger] l.acts[i])
}

/// The client of `l` stays at the address `x`: every datagram that came for the connection is from there, and no packet opened answers a path
/// challenge.
pub open spec fn one_address(h: Seq<Ev>, l: Life, x: Addr) -> bool {
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv && came_for(h, l, at) ==> ev_peer(h[at]) == x
    &&& forall|i: int| 0 <= i < l.acts.len() ==> match #[trigger] l.acts[i] {
        Act::Opened { at, p, .. } => ev_peer(h[at]) == x && forall|n: int| 0 <= n < p.frames.len() ==> !((#[trigger] p.frames[n]) is PathResponse),
        Act::Refused { at, .. } => ev_peer(h[at]) == x,
        Act::Dropped { .. } | Act::Path { .. } => false,
        _ => true,
    }
}

/// From act `i` on the connection of the acts `a` has ended: loss recovery does nothing, and every datagram carries CONNECTION_CLOSE alone.
pub open spec fn quits(a: Seq<Act>, i: int) -> bool {
    forall|m: int| i <= m < a.len() ==> match #[trigger] a[m] {
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
        Act::Sent { ps, .. } => forall|n: int, f: int| 0 <= n < ps.len() && 0 <= f < ps[n].frames.len() ==> #[trigger] ps[n].frames[f] is ConnectionClose,
        _ => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# OnPacketsLost(lost_packets):
/// The controller may take packet `y` after the acts `a`: it was acknowledged or declared lost, and not taken. RFC 9002 B.8 answers a loss
/// when the packet is declared lost, and a server that does so later may find the keys of its space gone (§6.4): it may still take the
/// packet, and only must not grow the window for it. That each such packet is taken is demanded only while its space is held
/// (`uncounted`).
pub open spec fn takeable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Pkt, grow: bool) -> bool {
    &&& y.counts && (is_acked(a, y.k, y.pn) || is_lost(a, y.k, y.pn)) && !is_counted(a, y.k, y.pn)
    &&& grow ==> !discarded(h, cfg, l, a, y.k)
}

/// Packet `pn` of `k` left, and the congestion controller may take it.
#[verifier::opaque]
pub open spec fn to_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(y) && takeable(h, cfg, l, a, y, grow)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO period is the amount of time that a sender ought to wait for
//# an acknowledgment of a sent packet.
/// The probe timeout of `k` has expired after the acts `a`. `act_ok` asks it too, and that the anti-amplification limit let the probe out
/// (`probes_let`).
#[verifier::opaque]
pub open spec fn pto_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a)
}

/// Act `i` of `a`, if it acknowledges a packet, says what the last packet opened does; if it loses one, `lost_ok` allows it; if a probe timeout expires, it was due (`pto_due`); if it counts
/// persistent congestion, two packets show it that none before had counted (`lasts_anew`); and before a clock is read, a packet opened or a datagram sent all that the last
/// packet decided is done, unless the connection ends or has ended. `act_ok` asks this and more: rows
/// mm-rec-paths and mm-rec-acts say what is between.
pub open spec fn ruled_right(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    let b = a.take(i);
    match a[i] {
        Act::Acked { k, pn } => find_pkt(pkts(h, b), k, pn) matches Some(y) && y.counts && outstanding(h, cfg, l, b, y) && fated(h, cfg, l, b, y)
            == Some(false),
        Act::Lost { k, pn, est, mad } => lost_ok(h, cfg, l, b, k, pn, est, mad),
        Act::Counted { k, pn, grow } => to_count(h, cfg, l, b, k, pn, grow),
        Act::Pto { k } => pto_due(h, cfg, l, b, k),
        Act::Persist { to } => lasts_anew(h, cfg, l, b, to),
        Act::Tick { .. } | Act::Opened { .. } | Act::Sent { .. } => settled(h, cfg, l, b) || ending(h, cfg, l, b) || quits(a, i),
        _ => true,
    }
}

/// B7 and B8, in part, of a client that stays at one address.
#[verifier::opaque]
pub open spec fn rulings_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|x: Addr| #[trigger] one_address(h, l, x) ==> forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] ruled_right(h, cfg, l, l.acts, i)
}

/// The conjuncts of `accounts` on loss recovery's acts that are proved, of the server's own whole lives (`woven::whole`).
pub open spec fn recovery_proved(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& forall|j: int| 0 <= j < ls.len() ==> decided_once(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> rulings_kept(h, cfg, #[trigger] ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> probes_let(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> grows_met(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> woken_by(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> crate::fits_run::all_fits(h, cfg, ls[j], x, ls[j].acts)
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> rests(h, cfg, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> rests_anywhere(h, cfg, #[trigger] ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> gone_waited(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> rests(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> gone_kept(h, cfg, ls[j])
    &&& forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) ==> gone_took(h, cfg, ls[j])
}

/// Every datagram sent has its cause.
pub open spec fn sents_for(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> sent_for(h, cfg, ls, at)
}

/// The conjuncts of `accounts` that are proved: the server ensures them of its own lives after every turn (`story::accounted_by`,
/// docs/areas/cl-lift.md).
pub open spec fn accounts_proved(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& accounts_woven(h, cfg, ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> closes_known(h, cfg, #[trigger] ls[j]) && errors_end(h, cfg, ls[j]) && dgrams_sealed(h, cfg, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> tokens_ok(h, cfg, #[trigger] ls[j]) && ids_drawn_for(h, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> goaways_ok(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::rested::acts_rested(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::client_reset::acts_reset(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> gone_known(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::spent::dgrams_unspent(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> dgrams_spun(#[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> resets_unreplied(#[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> stays_home(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> closes_first(h, cfg, #[trigger] ls[j]) && closes_timely(h, cfg, ls[j]) && theirs_last(h, cfg, ls[j]) && resets_last(ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> refused_live(h, cfg, #[trigger] ls[j])
}

/// The first part of them: all but why the server closed, that an error ended a connection, which keys were in use, whose the tokens and IDs
/// are, the GOAWAYs and what is left of a packet taken. All of `accounts_proved` is proved of the server's whole lives too, with loss recovery's acts
/// (`blind::lemma_blind_accounts`, `blind_rest::lemma_blind_proved`).
pub open spec fn accounts_woven(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& begins_with(h, cfg)
    &&& forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]) && numbers_rise(h, ls[j]) && credit_kept(h, cfg, ls[j]) && causes_kept(h, ls[j]) && ids_numbered(h, ls[j])
        && close_last(ls[j]) && reads_heard(h, ls[j])
        && replies_owed(h, cfg, ls[j]) && crypto_said(h, cfg, ls[j]) && crypto_given(h, cfg, ls[j])
        // the server's own configuration names no connection (`UnitsApi::lemma_wf`)
        && (crate::tp_ids::params_plain(cfg) ==> params_told(h, cfg, ls[j]))
    &&& forall|j: int| 0 <= j < ls.len() ==> dgrams_wired(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> room_kept(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> amp_kept(h, cfg, #[trigger] ls[j]) && echoes_kept(h, ls[j]) && closes_kept(h, ls[j])
    &&& owned_once(ls)
    &&& one_clock(h)
    &&& draws_apart(ls)
    &&& resets_apart(h, cfg, ls)
    &&& sents_for(h, cfg, ls)
    &&& forall|j: int, k: int| 0 <= j < k < ls.len() ==> ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k])
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at)
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at)
}

/// A later datagram of the turn that a connection was born in: the packets of it that open are opened, and one in error ends the connection, as
/// of any datagram (`received_ok`, which reads the connection by its turn's clock read, and in this turn there is none). What the connection had
/// done when the datagram was taken up is read as its first act alone, so only what the Initial keys open is asked for.
pub open spec fn born_turn_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    !unlucky_turn(h, ls, at) ==> forall|j: int| 0 <= j < ls.len() && born_with(h, #[trigger] ls[j], at) && !gone_by(ls[j], at) && takes_from(
        h,
        ls[j].acts.take(1),
        ev_peer(h[at]),
    ) ==> ends_in_ended_token(h, cfg, ls, at) || {
        &&& all_opened(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
        &&& errors_seen(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
    }
}

/// Life `l` was born before `h[at]`, in the turn that `h[at]` came in.
pub open spec fn born_with(h: Seq<Ev>, l: Life, at: int) -> bool {
    l.acts.len() > 0 && born(l) < at && tick_of(h, born(l)) == tick_of(h, at)
}

/// The connections `ls` account for the whole history, and nothing in it is counted twice.
pub open spec fn accounts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& accounts_proved(h, cfg, ls)
    &&& recovery_proved(h, cfg, ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> life_ok_in(h, cfg, ls, #[trigger] ls[j])
    &&& forall|j: int, m: int, n: int, d: Duty| 0 <= j < ls.len() ==> #[trigger] moves(h, cfg, ls, j, m, n, d)
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at)
    &&& born_turns(h, cfg, ls)
}

/// `born_turn_heard`, of every datagram received.
#[verifier::opaque]
pub open spec fn born_turns(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> born_turn_heard(h, cfg, ls, at)
}

// =====================================================================================================================
// F and G. Memory and time
// =====================================================================================================================

/// What the server measures of itself after a turn: the bytes each connection holds, the bytes held in all, and the
/// steps each turn so far took and the bytes it asked of the allocator (one entry per clock read each); and the most
/// bytes held at any moment before the first turn, the two files included.
pub struct Res {
    pub conns: Seq<nat>,
    pub mem: nat,
    pub steps: Seq<nat>,
    pub asked: Seq<nat>,
    pub boot: nat,
}

/// The most bytes one connection holds, and the server in all.
pub open spec fn max_conn_bytes() -> nat {
    mem_conn()
}

pub open spec fn mem_bounded(r: Res) -> bool {
    &&& r.conns.len() <= quic::route::MAX_CONNS
    &&& forall|i: int| 0 <= i < r.conns.len() ==> #[trigger] r.conns[i] <= max_conn_bytes()
    &&& r.mem <= r.conns.fold_left(0nat, |s: nat, x: nat| s + x) + mem_tables()
    &&& r.mem <= MEM_TOTAL()
}

/// Whose bytes they are: each connection the server counts is one of `ls` that is not over, no two the same. So a connection that has ended holds nothing, and a
/// server where every one has ended holds its tables and no more (`mem_bounded`). `MAX_CONNS` alone let it keep the bytes of the dead, up to that many.
pub open spec fn held_for(ls: Seq<Life>, r: Res) -> bool {
    r.conns.len() <= not_over(ls).len()
}

pub open spec fn not_over(ls: Seq<Life>) -> Set<int> {
    vstd::set_lib::set_int_range(0, ls.len() as int).filter(|j: int| !(ls[j].acts.last() is Gone))
}

/// The positions of the clock reads: turn `i` is `h` from the `i`-th to the next.
pub open spec fn clocks(h: Seq<Ev>) -> Seq<int>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else if h.last() is Clock {
        clocks(h.drop_last()).push(h.len() - 1)
    } else {
        clocks(h.drop_last())
    }
}

pub open spec fn turn_of(h: Seq<Ev>, i: int) -> Seq<Ev> {
    let c = clocks(h);
    h.subrange(c[i], if i + 1 < c.len() { c[i + 1] } else { h.len() as int })
}

/// Every turn's steps are bounded by the bytes it received and sent. That a turn ends is `turn`'s termination.
pub open spec fn cost_ok(h: Seq<Ev>, r: Res) -> bool {
    &&& r.steps.len() == clocks(h).len()
    &&& forall|i: int| 0 <= i < r.steps.len() ==> #[trigger] r.steps[i] <= x_turn(
        recv_bytes(turn_of(h, i)),
        sent_bytes(turn_of(h, i)),
        n_max(),
    )
}

/// The datagrams `h` sends.
pub open spec fn dgrams_out(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        dgrams_out(h.drop_last()) + if h.last() is Sent {
            1nat
        } else {
            0
        }
    }
}

/// Every turn's requests to the allocator, in bytes, are bounded by the bytes it received and the datagrams it sent, and by
/// `TURN_MEM`. The requests are those the code reports (`Budget::asked`). If each buffer is reported at its size, which is not
/// proved (carryover mem-ask-sites), the server holds at most `MEM_TOTAL + TURN_MEM` at any moment
/// (`crate::peak::theorem_peak_shipped`).
#[verifier::opaque]
pub open spec fn peak_ok(h: Seq<Ev>, asked: Seq<nat>) -> bool {
    &&& asked.len() == clocks(h).len()
    &&& forall|i: int| 0 <= i < asked.len() ==> #[trigger] asked[i] <= m_turn(
        recv_bytes(turn_of(h, i)),
        dgrams_out(turn_of(h, i)),
    ) && asked[i] <= TURN_MEM()
}

// =====================================================================================================================
// The master theorem's statement
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.  These transport parameters SHOULD also
//# provide at least 1,024 bytes of flow-control credit to each
//# unidirectional stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.1
//# In order to
//# permit these streams to open, an HTTP/3 server SHOULD configure non-
//# zero minimum values for the number of permitted streams and the
//# initial stream flow-control window.  So as to not unnecessarily limit
//# parallelism, at least 100 request streams SHOULD be permitted at a
//# time.
/// The configuration lets a client speak HTTP/3, and send requests: a server that permits none is owed none and answers none.
pub open spec fn params_ok(cfg: SpecConfig) -> bool {
    &&& cfg.params@.initial_max_streams_uni >= 3 && cfg.params@.initial_max_stream_data_uni >= 1024
    &&& cfg.params@.initial_max_streams_bidi >= 100 && cfg.params@.initial_max_stream_data_bidi_remote > 0
    &&& cfg.params@.initial_max_data > 0
    &&& 0 < cfg.params@.max_idle_timeout <= idle_most()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its transport
//# parameters (Section 18.2), the connection is silently closed and its
//# state is discarded when it remains idle for longer than the minimum of
//# the max_idle_timeout value advertised by both endpoints.
/// The longest idle timeout, in milliseconds: ten minutes. An RFC lets a server give none, and then a client that says nothing more keeps its
/// place for good: as many such as the server has places for, and it refuses everyone else (`crowded`), RFC 9000 §21.6's "restricting the length of time
/// an endpoint is allowed to stay connected" (docs/rca/2026-12-26-crowded-by-strangers.md).
pub open spec fn idle_most() -> u64 {
    600_000
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//# For this design to work,
//# the token MUST be covered by integrity protection against
//# modification or falsification by clients.
// scope: For this design to work: our Retry tokens are checked by their seal alone, so its key is the design.
/// The key of our Retry tokens is 32 bytes and the static key of our reset tokens 16 others that the operating system's random source drew for them, before the first clock read: a draw
/// `drawn_at` gives no other use.
pub open spec fn key_drawn(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    exists|q: int| 0 <= q < h.len() && tick_of(h, q) == 0 && ((#[trigger] h[q]) matches Ev::Rand { bytes } && bytes.len() >= RAND_POOL && cfg.retry_key
        == bytes.subrange(OPEN_LEN + 16, OPEN_LEN + 48) && cfg.reset_key == bytes.subrange(OPEN_LEN + 48, OPEN_LEN + 64))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# UDP datagrams MUST NOT be fragmented at the IP layer.
//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# In IPv4 [IPv4], the Don't Fragment (DF) bit MUST be set if possible, to
//# prevent fragmentation on the path.
/// Before its first clock read the server asked the kernel not to fragment its datagrams, and was not refused. That the
/// kernel then does so is TRUSTED.md premise (iii).4.
pub open spec fn df_asked(h: Seq<Ev>) -> bool {
    h.len() > 1 && h[1] == (Ev::DfRequested { ok: true })
}

/// What the server guarantees of a history `h` under configuration `cfg`, with its own measurements `r`: the connections
/// `ls` account for every datagram in and out by the RFCs' rules (A to E), within its memory (F) and time (G).
pub open spec fn master(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res) -> bool {
    &&& params_ok(cfg)
    &&& df_asked(h)
    &&& key_drawn(h, cfg)
    &&& accounts(h, cfg, ls)
    &&& mem_bounded(r)
    &&& held_for(ls, r)
    &&& cost_ok(h, r)
    &&& peak_ok(h, r.asked)
    &&& r.boot <= BOOT_MEM()
}

/// A turn only adds to the account: `ls` becomes `ls2`.
pub open spec fn grows(ls: Seq<Life>, ls2: Seq<Life>) -> bool {
    &&& ls.len() <= ls2.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> life_grows(#[trigger] ls[j], ls2[j])
}

pub open spec fn life_grows(l: Life, m: Life) -> bool {
    &&& l.odcid == m.odcid && l.tp == m.tp
    &&& l.ids.submap_of(m.ids) && l.chals.submap_of(m.chals)
    &&& l.acts.is_prefix_of(m.acts)
    &&& forall|id: u64| #[trigger] l.out.contains_key(id) ==> m.out.contains_key(id) && l.out[id].is_prefix_of(m.out[id])
}

} // verus!
