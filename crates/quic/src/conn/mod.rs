//! The server's QUIC connection (RFC 9000): one `Connection` joins the packet number spaces,
//! CRYPTO streams, `Streams`, connection IDs, paths and lifecycle. Sans-IO: the shell hands in
//! decrypted packets, datagram sizes, times and randomness, and the TLS calls below.
//!
//! Caller obligations, which `Connection` cannot state as `requires`:
//! - Drain `poll_stream_events` after every `on_datagram` and every `backlog_step` (its `Streams::deliver_some`
//!   hands over at most `B_PUMP` bytes per call, D13): `events` is bounded only by that.
//!   `H3Server::pump` discharges this; 3e drives `Connection` before any stream exists.
//! - After `on_timeout(now)`, poll `poll_transmit` to None before sleeping until `next_timeout`:
//!   `settled_later` proves that timer is then later than `now`, so the sleep cannot spin. That the
//!   poll loop ends is not proved, so cap the polls per wake, as the tests' `drain` does at 1024.
//! - Apply each `poll_cid_updates` output to the `CidTable`, in order, before routing the next
//!   datagram. Then the table holds only tokens of CIDs we have used and never those of retired
//!   CIDs (§10.3.1), each connection registers at most `PEER_CID_CAP` tokens, and
//!   `CidTable::apply(AddToken)` never fails at `MAX_TOKENS`. `tokens_registered` can lag
//!   `used_tokens()` between polls (a retirement in `on_new_cid` shrinks the latter), so that is
//!   an ensures of `poll_cid_updates` and not part of `wf`.
//!
//! Registration: every active local CID, and `odcid` while the Initial space is live, goes
//! through `cid_updates`. Each `issue` pushes its `Add`, each retirement its `Remove`,
//! `discard(Initial)` the `Remove(odcid)`, and a `Remove` is queued before its replacement `Add`.
//! So at every prefix of a poll a connection owns at most `ISSUE_CAP_ACTIVE` active CIDs plus
//! `odcid`, `PER_CONN` table entries, and `apply(Add)` fails only on a key collision.
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::multiset::Multiset;

use crate::ack::*;
use crate::ack_track::*;
use crate::cid::*;
use crate::codes::*;
use byteq::capvec::CapVec;
use byteq::queue::MAX_QUEUE;
use crate::crypto_stream::*;
#[allow(unused_imports)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::frame::*;
use crate::handshake::*;
use crate::lifecycle::*;
use crate::path::*;
use crate::payload::*;
use crate::pn::*;
use crate::recovery::*;
use crate::recv_stream::*;
use crate::route::*;
use crate::send_stream::*;
use crate::sent::*;
use crate::streams::*;
// Used only in contracts, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::idq::IDQ_CAP;
#[allow(unused_imports)]
use crate::ring::*;
use crate::tp::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::amp::*;
#[allow(unused_imports)]
use wire::varint::*;

mod parts;
mod tx_spec;
pub use tx_spec::*;
mod tx_collect;
mod tx_commit;
mod tx_build;
mod tx_close;
mod getters;
mod helpers;
mod rx;
mod rx_frames;
mod cids;
mod close;
mod tls;
mod app;
mod poll;
mod timers;
#[allow(unused_imports)]
pub use helpers::*;
#[cfg(verus_keep_ghost)]
use helpers::covers;
#[cfg(feature = "test-support")]
mod test_support;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

/// The randomness each call that needs it takes: `rand[0..96]` is four 24-byte CID slices (CID
/// and reset token), `rand[96..128]` four 8-byte PATH_CHALLENGE slices, `rand[128]` the spin bit.
pub const RAND_LEN: usize = 129;

pub const H3_ALPN: [u8; 2] = *b"h3";

/// The budget one `pump_backlog` call gives each kind of backlog, each charged at its kind's rate: CRYPTO bytes handed
/// to TLS, STREAM bytes delivered from the queue's head, that head's send-side teardown slot reaped, and the teardown
/// slots freed (`backlog_step`: `B_PUMP + c_dsome()` in all).
pub const B_PUMP: u64 = 4096;

/// The receive pipeline's cost per unit of load (9b2 Task 10d; `crypto_count::plains_load`: one per packet and per
/// frame, plus each CRYPTO or STREAM data byte, at most the datagram's length). The largest cost of one unit is an ACK
/// frame's removals (`c_ack()` = 94,395); a CRYPTO frame costs at most `13·d + 16,570` (`CryptoStream::on_crypto_c`),
/// a stream-layer frame `c_srx` (at most `26·d + 6,000`), a packet's `validate_hs_path` one retire (1,654). Loose for
/// every frame kind, the ACK's about 2x since scaffold Task 15 (`c_gc` charges a terminal ring's slots, not pages): a
/// per-datagram removal bound would tighten it (carryover cost-9b2-loose-unit, 9b4).
pub open spec fn c_unit() -> nat {
    200_000
}

/// What `on_datagram` frees of what it is handed (9b2 Task 10d fix round 2: frees are charged where the values are
/// dropped): per packet its four buffers (`dcid`, `scid`, `token`, the `frames` vector) and two per frame (its one
/// heap buffer, at most: CRYPTO or STREAM data, an ACK's ranges, a CID, a close reason, and one spare). At most four
/// per unit of load (`lemma_pdrop`).
pub open spec fn c_pdrop(ps: Seq<SpecPlain>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        c_pdrop(ps.drop_last()) + 4 + 2 * ps.last().frames.len()
    }
}

/// `on_datagram`'s fixed drops and copy when it is handed a packet or an error header (with neither, it frees and
/// copies nothing): the `packets` vector, the error header's four buffers, and the first packet's DCID (`first`: at
/// most `MAX_CID_LEN` = 20 bytes copied into one buffer, allocated and freed).
pub open spec fn c_dgfix() -> nat {
    1 + 4 + 22
}

/// A packet drops at most four per unit of its load: it loads one, and each frame at least one.
proof fn lemma_pdrop(ps: Seq<SpecPlain>)
    ensures
        c_pdrop(ps) <= 4 * plains_load(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_pdrop(ps.drop_last());
        lemma_frames_load_ge(ps.last().frames);
    }
}

/// Each frame loads at least one.
proof fn lemma_frames_load_ge(fs: Seq<SpecFrame>)
    ensures
        fs.len() <= frames_load(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_frames_load_ge(fs.drop_last());
    }
}

/// `on_datagram`'s bound over a load: `c_unit()` per unit for the work, four per unit for the drops (`c_pdrop`), and
/// the fixed drops and copy (`c_dgfix`).
pub open spec fn c_dgram(load: nat) -> nat {
    c_unit() * load + 4 * load + c_dgfix()
}

/// The receive pipeline's bound for a datagram of `n` bytes: `c_dgram(n)`, so `c_unit() + 4` per byte and
/// `c_dgfix()`. Closed, so callers outside this module reason with `lemma_pipe_le` and `lemma_pipe_mono` only (a
/// product with `c_unit()` slows their proofs).
pub closed spec fn c_pipe(n: nat) -> nat {
    c_dgram(n)
}

/// A cost within `c_dgram` of a load within `n` bytes is within `c_pipe(n)`.
pub proof fn lemma_pipe_le(c: nat, load: nat, n: nat)
    requires
        c <= c_dgram(load),
        load <= n,
    ensures
        c <= c_pipe(n),
{
    assert(c_unit() * load + 4 * load <= c_unit() * n + 4 * n) by (nonlinear_arith)
        requires
            load <= n,
    ;
}

/// `c_pipe` grows with the bytes.
pub proof fn lemma_pipe_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        c_pipe(a) <= c_pipe(b),
{
    assert(c_unit() * a + 4 * a <= c_unit() * b + 4 * b) by (nonlinear_arith)
        requires
            a <= b,
    ;
}

/// An ACK frame's stream removals (`Streams::gc` through `on_frame_acked`): no entry is added while one ACK is
/// processed, so at most every entry once.
pub open spec fn c_ack() -> nat {
    max_entries() * c_gc()
}

/// Each frame's cost is within `c_unit()` per unit of its load: a CRYPTO frame's (`on_crypto_c`), a stream-layer
/// frame's (`c_srx`) and an ACK frame's (`c_ack`).
proof fn lemma_frame_unit(f: SpecFrame)
    ensures
        f matches SpecFrame::Crypto { data, .. } ==> c_crypto(data.len()) <= c_unit() * frame_load(f),
        is_stream_layer_frame(f) ==> c_srx(f) <= c_unit() * frame_load(f),
        c_ack() <= c_unit() * frame_load(f),
        crate::avl::c_join2() * 127 + 1 + c_sfree() <= c_unit(),
{
    let b = frame_bytes(f);
    assert(c_unit() * (1 + b) == 200_000 + 200_000 * b) by (nonlinear_arith)
        requires
            c_unit() == 200_000,
    ;
    assert(c_gc() == 465) by (compute_only);
    if let SpecFrame::Crypto { data, .. } = f {
        lemma_c_crypto(data.len());
    }
    if let SpecFrame::Stream { data, .. } = f {
        let d = data.len();
        let q = d / (PAGE as nat);
        assert(256 * q <= d) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, 256);
        }
        assert(c_feed(f) == 9 * (d + 512) + 258 + 16 * (d + q + 2) + 1);
        assert(c_srx(f) == c_feed(f) + c_gc());
        assert(c_srx(f) <= 26 * d + 6000);
    }
}

/// `on_packet`'s cost: its frames' (`c_unit()` per unit of their load) and at most one retire (`validate_hs_path`),
/// within the packet's own unit. A lemma, so `on_packet` sees neither the frame bounds nor the product (the frame
/// bounds' constants moved its rlimit 3.7M -> 7.9M, Task 15 fix round).
proof fn lemma_packet_cost(cf: nat, cd: nat, fl: nat, pl: nat)
    requires
        cf <= c_unit() * fl,
        cd <= crate::avl::c_join2() * 127 + 1 + c_sfree(),
        pl == 1 + fl,
    ensures
        cf <= c_unit() * pl,
        cf + cd <= c_unit() * pl,
{
    lemma_frame_unit(SpecFrame::Padding);
    assert(c_unit() * pl == c_unit() + c_unit() * fl) by (nonlinear_arith)
        requires
            pl == 1 + fl,
    ;
}

/// Charges against removals add up: `(n0 − n1)` removals then `(n1 − n2)` more are `(n0 − n2)`.
proof fn lemma_tele(w: nat, c: nat, n0: int, n1: int, n2: int)
    requires
        w <= (n0 - n1) * c_gc(),
        c <= (n1 - n2) * c_gc(),
    ensures
        w + c <= (n0 - n2) * c_gc(),
{
    assert((n0 - n1) * c_gc() + (n1 - n2) * c_gc() == (n0 - n2) * c_gc()) by (nonlinear_arith);
}

/// A loop's charge: `c_unit()` per unit of load so far, one more step's within its own load, and the prefix within the
/// whole.
proof fn lemma_unit_step(work: nat, c: nat, before: nat, step: nat, all: nat, after: nat)
    requires
        work >= c,
        work - c <= c_unit() * before,
        c <= c_unit() * step,
        after == before + step,
        after <= all,
    ensures
        work <= c_unit() * after,
        work <= c_unit() * all,
{
    assert(c_unit() * before + c_unit() * step == c_unit() * after) by (nonlinear_arith)
        requires
            after == before + step,
    ;
    assert(c_unit() * after <= c_unit() * all) by (nonlinear_arith)
        requires
            after <= all,
    ;
}

/// `backlog_step`'s STREAM half (`Streams::deliver_some` with `B_PUMP`): the delivery, the reaping of the head's
/// sending part's teardown slot (its own `B_PUMP`, D10 (e)), the id lookup and the entry's removal, and its buffers
/// freed.
pub open spec fn c_dsome() -> nat {
    c_rd() * (B_PUMP as nat + B_PUMP as nat / (PAGE as nat) + 2) + B_PUMP as nat + 2 * max_entries() + 3 + c_rempty()
        + c_sfree()
}

/// The most `Connection::rx_measure` reaches (`lemma_rx_measure`): a full stream queue of windows, every sending part's
/// weighted nodes (live or dead), the open weight, and the CRYPTO send contexts' nodes under the queue's bound.
pub open spec fn rx_cap() -> nat {
    rx_cap_q() + rx_cap_d() + max_entries() + 1 + 2 * rx_cap_c()
}

/// A full stream queue of windows, and every live sending part's weighted nodes.
pub open spec fn rx_cap_q() -> nat {
    (IDQ_CAP * (MAX_RECV_WINDOW + 1)) as nat
}

/// The dead streams' measure (`DeadStreams::lemma_measure`), which bounds the live parts' weight too.
pub open spec fn rx_cap_d() -> nat {
    (max_entries() * (1 + 2058 * kw()) + 1) as nat
}

/// A CRYPTO send context's weighted nodes (`SendStream::lemma_weight_max`).
pub open spec fn rx_cap_c() -> nat {
    3 * ((byteq::queue::MAX_QUEUE as nat) / (crate::ranges::FLOOR as nat) + crate::ranges::MAX_FLUSH as nat)
}

pub open spec fn space_idx(k: PacketKind) -> int {
    match k {
        PacketKind::Initial => 0,
        PacketKind::Handshake => 1,
        PacketKind::OneRtt => 2,
    }
}

/// HANDSHAKE_DONE (§19.20): not due, owed, sent and unacknowledged, or acknowledged.
pub enum HsDone {
    No,
    Pending,
    Sent,
    Acked,
}

// =============================================================================
// What `wf` says of the ghost log
// =============================================================================

/// The `Sent` sizes of an amplification trace, in order.
pub open spec fn sent_entries(t: Seq<AmpEv>) -> Seq<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Sent(n) => sent_entries(t.drop_last()).push(n),
            _ => sent_entries(t.drop_last()),
        }
    }
}

/// The lengths of the datagrams logged on path `q`, in order.
pub open spec fn log_sends(log: Seq<SpecOutDatagram>, q: PathId) -> Seq<nat>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().path == q {
        log_sends(log.drop_last(), q).push(out_datagram_len(log.last()))
    } else {
        log_sends(log.drop_last(), q)
    }
}

/// The packet numbers of the packets of kind `k`, in order.
pub open spec fn packets_pns(s: Seq<SpecOutPacket>, k: PacketKind) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last().kind == k {
        packets_pns(s.drop_last(), k).push(s.last().pn)
    } else {
        packets_pns(s.drop_last(), k)
    }
}

/// The packet numbers of space `k` across the log, in order.
pub open spec fn log_pns(log: Seq<SpecOutDatagram>, k: PacketKind) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_pns(log.drop_last(), k) + packets_pns(log.last().packets, k)
    }
}

/// Strictly increasing, and below `next` (`SentPackets::next_pn`).
pub open spec fn pns_ok(s: Seq<u64>, next: u64) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < next
}

/// Some active peer CID we have used is `c`. An unused one is held by no path, so `use_next()`
/// gives a new destination its own CID, and every CID we send with has its token in
/// `used_tokens()`.
pub open spec fn used_cid(e: Seq<PeerEntry>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c && e[i].3
}

/// `cid_updates` carries our CIDs only; `poll_cid_updates` adds the token updates.
pub open spec fn cids_only(s: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] is Add || s[i] is Remove
}

/// No `AddToken` precedes a `RemoveToken`: otherwise a connection briefly holds more than
/// `PEER_CID_CAP` tokens, and with every connection at the cap `AddToken` fails at `MAX_TOKENS`.
pub open spec fn removes_before_adds(s: Seq<CidUpdate>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() && #[trigger] s[i] is AddToken ==> !(#[trigger] s[j] is RemoveToken)
}

/// Each token update in `s` is a real change from `before` to `after`.
pub open spec fn tokens_changed(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> match #[trigger] s[i] {
            CidUpdate::RemoveToken(t) => before.contains(t) && !after.contains(t),
            CidUpdate::AddToken(t) => after.contains(t) && !before.contains(t),
            _ => true,
        }
}

/// `s` holds a token update for every change from `before` to `after`.
pub open spec fn tokens_covered(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    &&& forall|i: int|
        0 <= i < before.len() && !after.contains(before[i]) ==> s.contains(
            CidUpdate::RemoveToken(#[trigger] before[i]),
        )
    &&& forall|i: int|
        0 <= i < after.len() && !before.contains(after[i]) ==> s.contains(
            CidUpdate::AddToken(#[trigger] after[i]),
        )
}

/// The reason phrase a close keeps: its first 64 bytes (`Lifecycle::enter_closing`'s cap).
pub open spec fn reason_cap(r: Seq<u8>) -> Seq<u8> {
    r.take(if r.len() > 64 { 64int } else { r.len() as int })
}

// =============================================================================
// Pieces in flight (D10 (b))
// =============================================================================

/// Per space, the pieces polled and not yet recorded, or taken with their record and not yet reported: empty between
/// pub calls (`settled`), so it is ghost and bounded by one call (D10 (b); not `polled`, P8's ghost).
pub ghost struct PendPieces {
    pub i: Multiset<PieceKey>,
    pub h: Multiset<PieceKey>,
    pub o: Multiset<PieceKey>,
}

pub open spec fn pend_empty() -> PendPieces {
    PendPieces { i: Multiset::empty(), h: Multiset::empty(), o: Multiset::empty() }
}

pub open spec fn pend_of(p: PendPieces, k: PacketKind) -> Multiset<PieceKey> {
    match k {
        PacketKind::Initial => p.i,
        PacketKind::Handshake => p.h,
        PacketKind::OneRtt => p.o,
    }
}

/// Every space's `pend` but `k`'s as in `p0`.
pub open spec fn pend_kept_but(p0: PendPieces, p1: PendPieces, k: PacketKind) -> bool {
    &&& !(k is Initial) ==> p1.i == p0.i
    &&& !(k is Handshake) ==> p1.h == p0.h
    &&& !(k is OneRtt) ==> p1.o == p0.o
}

/// `a` and `b` together (`Multiset::add`, named apart from the byteq cost fns the cost gate matches by `.add(`).
pub open spec fn msum(a: Multiset<PieceKey>, b: Multiset<PieceKey>) -> Multiset<PieceKey> {
    a.add(b)
}

pub open spec fn pend_with(p: PendPieces, k: PacketKind, m: Multiset<PieceKey>) -> PendPieces {
    match k {
        PacketKind::Initial => PendPieces { i: m, ..p },
        PacketKind::Handshake => PendPieces { h: m, ..p },
        PacketKind::OneRtt => PendPieces { o: m, ..p },
    }
}

/// The pieces of every record's frames, counted.
#[verifier::opaque]
pub open spec fn rec_pieces(rs: Seq<SentPacket>) -> Multiset<PieceKey>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Multiset::empty()
    } else {
        rec_pieces(rs.drop_last()).add(frame_pieces(rs.last()@.frames))
    }
}

/// A CRYPTO space: its pieces, counted, are exactly `f`; no STREAM or out-of-range piece.
pub open spec fn crypto_exact(m: Multiset<PieceKey>, f: Set<(u64, u64)>) -> bool {
    &&& forall|p: (u64, u64)| p != bad_piece() ==> #[trigger] m.count((None, p)) == ind(f, p)
    &&& forall|k: Option<u64>, p: (u64, u64)| k is Some || p == bad_piece() ==> #[trigger] m.count((k, p)) == 0
}

/// 1-RTT: per stream not reset, its pieces, counted, are exactly its flight; none out of range; before the peer's
/// transport parameters, no streams and no STREAM piece.
pub open spec fn stream_exact(m: Multiset<PieceKey>, st: Option<TxView>, no_peer_tp: bool) -> bool {
    &&& forall|k: Option<u64>| #[trigger] m.count((k, bad_piece())) == 0
    &&& st matches Some(v) ==> forall|id: u64, p: (u64, u64)|
        !v(id).0 && p != bad_piece() ==> #[trigger] m.count((Some(id), p)) == ind(v(id).1, p)
    &&& no_peer_tp ==> st is None && forall|id: u64, p: (u64, u64)| #[trigger] m.count((Some(id), p)) == 0
}

pub open spec fn tx_view_of(s: Option<Streams>) -> Option<TxView> {
    match s {
        Some(s) => Some(s.tx_view()),
        None => None,
    }
}

/// D10 (b): the records' pieces plus `pend`, per space, are the pieces in flight, each once (spec D10 (b);
/// re-review F1, F3). Over views, so a fn that leaves them equal keeps it with no lemma.
#[verifier::opaque]
pub open spec fn pieces_ok(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    no_peer_tp: bool,
    pend: PendPieces,
) -> bool {
    &&& crypto_exact(rec_pieces(ri).add(pend.i), fi)
    &&& crypto_exact(rec_pieces(rh).add(pend.h), fh)
    &&& stream_exact(rec_pieces(r1).add(pend.o), st, no_peer_tp)
}

/// The records of space `k` among the three.
pub open spec fn recs_of(ri: Seq<SentPacket>, rh: Seq<SentPacket>, r1: Seq<SentPacket>, k: PacketKind) -> Seq<
    SentPacket,
> {
    match k {
        PacketKind::Initial => ri,
        PacketKind::Handshake => rh,
        PacketKind::OneRtt => r1,
    }
}

/// The piece of a CRYPTO frame with data, sent in space `k` (Initial or Handshake).
pub open spec fn crypto_piece_of(f: SpecFrame) -> Option<(u64, u64)> {
    match f {
        SpecFrame::Crypto { offset, data } => if data.len() > 0 {
            Some((offset, (offset + data.len()) as u64))
        } else {
            None
        },
        _ => None,
    }
}

/// A new connection: no records, no flight, no streams, nothing pending.
#[verifier::spinoff_prover]
proof fn lemma_pieces_init()
    ensures
        pieces_ok(
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Set::empty(),
            Set::empty(),
            None,
            true,
            pend_empty(),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()).add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
}

/// In the poll window, space `k`'s `pend` grew from `m0` to `m1` by exactly the pieces the frames grew by.
pub open spec fn tracks(sf0: Seq<SpecFrame>, sf1: Seq<SpecFrame>, m0: Multiset<PieceKey>, m1: Multiset<PieceKey>) -> bool {
    frame_pieces(sf1).add(m0) == frame_pieces(sf0).add(m1)
}

/// The frames a record keeps (`record_frames`): the retransmittable ones, in order.
pub open spec fn retained(sf: Seq<SpecFrame>) -> Seq<SpecFrame>
    decreases sf.len(),
{
    if sf.len() == 0 {
        sf
    } else if retransmittable(sf.last()) {
        retained(sf.drop_last()).push(sf.last())
    } else {
        retained(sf.drop_last())
    }
}

/// One frame appended in the poll window: `pend` gains its piece, if it has one.
#[verifier::spinoff_prover]
proof fn lemma_tracks_push(sf: Seq<SpecFrame>, g: SpecFrame, m0: Multiset<PieceKey>)
    ensures
        tracks(sf, sf.push(g), m0, m0.add(ms_of(piece_of(g)))),
        piece_of(g) is None ==> m0.add(ms_of(piece_of(g))) == m0,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_push(sf, g);
    assert(frame_pieces(sf.push(g)).add(m0) =~= frame_pieces(sf).add(m0.add(ms_of(piece_of(g)))));
    assert(m0.add(Multiset::<PieceKey>::empty()) =~= m0);
}

/// Frames appended in the poll window (`poll_frames`): `pend` gains their pieces.
#[verifier::spinoff_prover]
proof fn lemma_tracks_append(sf: Seq<SpecFrame>, new: Seq<SpecFrame>, m0: Multiset<PieceKey>)
    ensures
        tracks(sf, sf + new, m0, m0.add(frame_pieces(new))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_add(sf, new);
    assert(frame_pieces(sf + new).add(m0) =~= frame_pieces(sf).add(m0.add(frame_pieces(new))));
}

/// The report loop's step: `pend` is the pieces of frames `j..` and `rest`; frame `j`'s piece is in it, and
/// leaving it leaves frames `j + 1..` and `rest`.
#[verifier::spinoff_prover]
proof fn lemma_pend_step(sf: Seq<SpecFrame>, j: int, rest: Multiset<PieceKey>)
    requires
        0 <= j < sf.len(),
    ensures
        piece_of(sf[j]) matches Some(key) ==> frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).count(key) > 0,
        frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).sub(ms_of(piece_of(sf[j]))) == frame_pieces(
            sf.subrange(j + 1, sf.len() as int),
        ).add(rest),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_from(sf, j);
    assert(frame_pieces(sf.subrange(j, sf.len() as int)).add(rest).sub(ms_of(piece_of(sf[j]))) =~= frame_pieces(
        sf.subrange(j + 1, sf.len() as int),
    ).add(rest));
}

/// The record loop's step: `pend` is `base` and the pieces of records `i..`; record `i`'s frames, then the rest.
#[verifier::spinoff_prover]
proof fn lemma_pend_rec_step(rs: Seq<SentPacket>, i: int, base: Multiset<PieceKey>)
    requires
        0 <= i < rs.len(),
    ensures
        base.add(rec_pieces(rs.subrange(i, rs.len() as int))) == frame_pieces(rs[i]@.frames).add(
            base.add(rec_pieces(rs.subrange(i + 1, rs.len() as int))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_rec_pieces_from(rs, i);
    assert(base.add(rec_pieces(rs.subrange(i, rs.len() as int))) =~= frame_pieces(rs[i]@.frames).add(
        base.add(rec_pieces(rs.subrange(i + 1, rs.len() as int))),
    ));
}

/// The loops' ends: nothing left but `base`.
#[verifier::spinoff_prover]
proof fn lemma_pend_end(sf: Seq<SpecFrame>, rs: Seq<SentPacket>, base: Multiset<PieceKey>)
    ensures
        frame_pieces(sf.subrange(sf.len() as int, sf.len() as int)).add(base) == base,
        base.add(rec_pieces(rs.subrange(rs.len() as int, rs.len() as int))) == base,
        rec_pieces(rs) == rec_pieces(rs).add(rec_pieces(Seq::<SentPacket>::empty())),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(frame_pieces);
    reveal(rec_pieces);
    assert(sf.subrange(sf.len() as int, sf.len() as int) =~= Seq::<SpecFrame>::empty());
    assert(rs.subrange(rs.len() as int, rs.len() as int) =~= Seq::<SentPacket>::empty());
    assert(frame_pieces(Seq::<SpecFrame>::empty()).add(base) =~= base);
    assert(base.add(rec_pieces(Seq::<SentPacket>::empty())) =~= base);
    assert(rec_pieces(rs).add(rec_pieces(Seq::<SentPacket>::empty())) =~= rec_pieces(rs));
}

/// A record of a packet whose frames' pieces are space `k`'s whole `pend`: `pieces_ok` holds after the push, and
/// nothing is pending (`commit_record`).
#[verifier::spinoff_prover]
proof fn lemma_pieces_record(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    rec: SentPacket,
    frames: Seq<SpecFrame>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        rec@.frames == retained(frames),
        pend == pend_with(pend_empty(), k, frame_pieces(frames)),
    ensures
        pieces_ok(
            if k is Initial { ri.push(rec) } else { ri },
            if k is Handshake { rh.push(rec) } else { rh },
            if k is OneRtt { r1.push(rec) } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_empty(),
        ),
{
    lemma_retained_pieces(frames);
    lemma_pieces_commit(ri, rh, r1, fi, fh, st, np, pend, k, rec);
    assert(pend_with(pend, k, Multiset::empty()) == pend_empty());
}

/// `pend` is empty but for space `k`'s; with that empty too, it is settled.
#[verifier::spinoff_prover]
proof fn lemma_pend_settled(p: PendPieces, k: PacketKind)
    ensures
        pend_kept_but(pend_empty(), p, k) && pend_of(p, k) == Multiset::<PieceKey>::empty() ==> p == pend_empty(),
        p == pend_empty() ==> pend_kept_but(pend_empty(), p, k) && pend_of(p, k) == Multiset::<PieceKey>::empty(),
{
}

/// `p1` is `p0` but for space `k`'s.
#[verifier::spinoff_prover]
proof fn lemma_pend_kept(p0: PendPieces, p1: PendPieces, k: PacketKind)
    requires
        pend_kept_but(p0, p1, k),
    ensures
        p1 == pend_with(p0, k, pend_of(p1, k)),
        pend_of(p1, k) == pend_of(p0, k) ==> p1 == p0,
{
}

/// A frame without a piece leaves the pieces as they were.
#[verifier::spinoff_prover]
proof fn lemma_pieces_push_none(sf: Seq<SpecFrame>, f: SpecFrame)
    requires
        piece_of(f) is None,
    ensures
        frame_pieces(sf.push(f)) == frame_pieces(sf),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_push(sf, f);
    assert(frame_pieces(sf).add(Multiset::<PieceKey>::empty()) =~= frame_pieces(sf));
}

#[verifier::spinoff_prover]
proof fn lemma_tracks_trans(
    a: Seq<SpecFrame>,
    b: Seq<SpecFrame>,
    c: Seq<SpecFrame>,
    m0: Multiset<PieceKey>,
    m1: Multiset<PieceKey>,
    m2: Multiset<PieceKey>,
)
    requires
        tracks(a, b, m0, m1),
        tracks(b, c, m1, m2),
    ensures
        tracks(a, c, m0, m2),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: PieceKey| #[trigger] frame_pieces(c).add(m0).count(x) == frame_pieces(a).add(m2).count(x) by {
        assert(frame_pieces(b).add(m0).count(x) == frame_pieces(a).add(m1).count(x));
        assert(frame_pieces(c).add(m1).count(x) == frame_pieces(b).add(m2).count(x));
    }
    assert(frame_pieces(c).add(m0) =~= frame_pieces(a).add(m2));
}

/// `tracks` from a start with no pieces and an empty `pend`: `pend` is the frames' pieces.
#[verifier::spinoff_prover]
proof fn lemma_tracks_from_empty(a: Seq<SpecFrame>, b: Seq<SpecFrame>, m1: Multiset<PieceKey>)
    requires
        tracks(a, b, Multiset::empty(), m1),
        frame_pieces(a) == Multiset::<PieceKey>::empty(),
    ensures
        m1 == frame_pieces(b),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: PieceKey| #[trigger] m1.count(x) == frame_pieces(b).count(x) by {
        assert(frame_pieces(b).add(Multiset::<PieceKey>::empty()).count(x) == frame_pieces(a).add(m1).count(x));
    }
    assert(m1 =~= frame_pieces(b));
}

/// A record's frames have the packet's pieces: the frames it drops have none.
#[verifier::spinoff_prover]
proof fn lemma_retained_pieces(sf: Seq<SpecFrame>)
    ensures
        frame_pieces(retained(sf)) == frame_pieces(sf),
    decreases sf.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if sf.len() > 0 {
        lemma_retained_pieces(sf.drop_last());
        lemma_frame_pieces_push(sf.drop_last(), sf.last());
        assert(sf.drop_last().push(sf.last()) =~= sf);
        if retransmittable(sf.last()) {
            lemma_frame_pieces_push(retained(sf.drop_last()), sf.last());
        } else {
            assert(piece_of(sf.last()) is None);
            assert(frame_pieces(sf.drop_last()).add(Multiset::<PieceKey>::empty()) =~= frame_pieces(sf.drop_last()));
        }
    } else {
        reveal(frame_pieces);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rec_pieces_push(rs: Seq<SentPacket>, r: SentPacket)
    ensures
        rec_pieces(rs.push(r)) == rec_pieces(rs).add(frame_pieces(r@.frames)),
{
    reveal(rec_pieces);
    assert(rs.push(r).drop_last() =~= rs);
}

#[verifier::spinoff_prover]
proof fn lemma_rec_pieces_add(a: Seq<SentPacket>, b: Seq<SentPacket>)
    ensures
        rec_pieces(a + b) == rec_pieces(a).add(rec_pieces(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(rec_pieces);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rec_pieces(a).add(rec_pieces(b)) =~= rec_pieces(a));
    } else {
        lemma_rec_pieces_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(rec_pieces(a + b) =~= rec_pieces(a).add(rec_pieces(b)));
    }
}

/// The records from `i` on: record `i`'s pieces, then the rest's.
#[verifier::spinoff_prover]
proof fn lemma_rec_pieces_from(rs: Seq<SentPacket>, i: int)
    requires
        0 <= i < rs.len(),
    ensures
        rec_pieces(rs.subrange(i, rs.len() as int)) == frame_pieces(rs[i]@.frames).add(
            rec_pieces(rs.subrange(i + 1, rs.len() as int)),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let one = seq![rs[i]];
    lemma_rec_pieces_add(one, rs.subrange(i + 1, rs.len() as int));
    assert(one + rs.subrange(i + 1, rs.len() as int) =~= rs.subrange(i, rs.len() as int));
    lemma_rec_pieces_push(Seq::empty(), rs[i]);
    assert(Seq::<SentPacket>::empty().push(rs[i]) =~= one);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()) == Multiset::<PieceKey>::empty());
    assert(rec_pieces(one) =~= frame_pieces(rs[i]@.frames));
}

/// The frames from `j` on: frame `j`'s piece, then the rest's.
#[verifier::spinoff_prover]
proof fn lemma_frame_pieces_from(sf: Seq<SpecFrame>, j: int)
    requires
        0 <= j < sf.len(),
    ensures
        frame_pieces(sf.subrange(j, sf.len() as int)) == ms_of(piece_of(sf[j])).add(
            frame_pieces(sf.subrange(j + 1, sf.len() as int)),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let one = seq![sf[j]];
    lemma_frame_pieces_add(one, sf.subrange(j + 1, sf.len() as int));
    assert(one + sf.subrange(j + 1, sf.len() as int) =~= sf.subrange(j, sf.len() as int));
    lemma_frame_pieces_push(Seq::empty(), sf[j]);
    assert(Seq::<SpecFrame>::empty().push(sf[j]) =~= one);
    reveal(frame_pieces);
    assert(frame_pieces(Seq::<SpecFrame>::empty()) == Multiset::<PieceKey>::empty());
}

/// An ACK's split: the acknowledged records' pieces and the rest's are all of them.
#[verifier::spinoff_prover]
proof fn lemma_rec_pieces_split(a: SpecAck, s: Seq<SentPacket>)
    ensures
        rec_pieces(s) == rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(rec_pieces);
    if s.len() == 0 {
        assert(rec_pieces(s) =~= rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))));
    } else {
        lemma_rec_pieces_split(a, s.drop_last());
        let x = acked_of(a, s.drop_last());
        let y = unacked_of(a, s.drop_last());
        if ack_contains_capped(a, s.last().pn) {
            assert(x.push(s.last()).drop_last() =~= x);
        } else {
            assert(y.push(s.last()).drop_last() =~= y);
        }
        assert(rec_pieces(s) =~= rec_pieces(acked_of(a, s)).add(rec_pieces(unacked_of(a, s))));
    }
}

/// Every piece of `pend` and the records, in `k`'s space, is counted the same: `pieces_ok` carries over.
#[verifier::spinoff_prover]
proof fn lemma_pieces_same(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    rk: Seq<SentPacket>,
    mk: Multiset<PieceKey>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        rec_pieces(rk).add(mk) == rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k)),
    ensures
        pieces_ok(
            if k is Initial { rk } else { ri },
            if k is Handshake { rk } else { rh },
            if k is OneRtt { rk } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, mk),
        ),
{
    reveal(pieces_ok);
}

/// A record of space `k`: its pieces leave `pend` for the records (`commit_record`).
#[verifier::spinoff_prover]
proof fn lemma_pieces_commit(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    rec: SentPacket,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        frame_pieces(rec@.frames) == pend_of(pend, k),
    ensures
        pieces_ok(
            if k is Initial { ri.push(rec) } else { ri },
            if k is Handshake { rh.push(rec) } else { rh },
            if k is OneRtt { r1.push(rec) } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, Multiset::empty()),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let rk = recs_of(ri, rh, r1, k).push(rec);
    lemma_rec_pieces_push(recs_of(ri, rh, r1, k), rec);
    assert(rec_pieces(rk).add(Multiset::<PieceKey>::empty()) =~= rec_pieces(recs_of(ri, rh, r1, k)).add(
        pend_of(pend, k),
    ));
    lemma_pieces_same(ri, rh, r1, fi, fh, st, np, pend, k, rk, Multiset::empty());
}

/// Records of space `k` removed in bulk (`on_ack`, `drain_inflight`): their pieces join `pend`.
#[verifier::spinoff_prover]
proof fn lemma_pieces_take(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    out: Seq<SentPacket>,
    rest: Seq<SentPacket>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        rec_pieces(recs_of(ri, rh, r1, k)) == rec_pieces(out).add(rec_pieces(rest)),
    ensures
        pieces_ok(
            if k is Initial { rest } else { ri },
            if k is Handshake { rest } else { rh },
            if k is OneRtt { rest } else { r1 },
            fi,
            fh,
            st,
            np,
            pend_with(pend, k, pend_of(pend, k).add(rec_pieces(out))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(rec_pieces(rest).add(pend_of(pend, k).add(rec_pieces(out))) =~= rec_pieces(recs_of(ri, rh, r1, k)).add(
        pend_of(pend, k),
    ));
    lemma_pieces_same(ri, rh, r1, fi, fh, st, np, pend, k, rest, pend_of(pend, k).add(rec_pieces(out)));
}

/// A CRYPTO poll in space `k`: the piece joins that context's flight and `pend`, fresh.
#[verifier::spinoff_prover]
proof fn lemma_pieces_poll(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    off: u64,
    len: nat,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        !(k is OneRtt),
        len > 0,
        off + len <= VARINT_MAX,
        !(if k is Initial { fi } else { fh }).contains((off, (off + len) as u64)),
    ensures
        pieces_ok(
            ri,
            rh,
            r1,
            if k is Initial { fi.insert((off, (off + len) as u64)) } else { fi },
            if k is Handshake { fh.insert((off, (off + len) as u64)) } else { fh },
            st,
            np,
            pend_with(pend, k, pend_of(pend, k).insert((None, (off, (off + len) as u64)))),
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let p = (off, (off + len) as u64);
    assert(p != bad_piece());
    let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
    assert(rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k).insert((None, p))) =~= m.insert((None, p)));
}

/// A STREAM poll (`Streams::poll_frames`): `new`'s pieces join `pend`, each stream's flight gains exactly them.
#[verifier::spinoff_prover]
proof fn lemma_pieces_poll_stream(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Streams,
    s1: Streams,
    np: bool,
    pend: PendPieces,
    new: Seq<SpecFrame>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, Some(s0.tx_view()), np, pend),
        tx_gained(s0, s1, new),
        forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j),
    ensures
        pieces_ok(ri, rh, r1, fi, fh, Some(s1.tx_view()), np, PendPieces { o: pend.o.add(frame_pieces(new)), ..pend }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let m = rec_pieces(r1).add(pend.o);
    let m2 = rec_pieces(r1).add(pend.o.add(frame_pieces(new)));
    assert(m2 =~= m.add(frame_pieces(new)));
    let v0 = s0.tx_view();
    let v1 = s1.tx_view();
    assert forall|id: u64, p: (u64, u64)| !v1(id).0 && p != bad_piece() implies #[trigger] m2.count((Some(id), p))
        == ind(v1(id).1, p) by {
        assert(s1.send_reset(id) == s0.send_reset(id));
        assert(m.count((Some(id), p)) == ind(s0.tx_flight(id), p));
        assert(frame_pieces(new).count((Some(id), p)) + ind(s0.tx_flight(id), p) == ind(s1.tx_flight(id), p));
    }
    assert forall|k: Option<u64>| #[trigger] m2.count((k, bad_piece())) == 0 by {
        assert(m.count((k, bad_piece())) == 0);
        assert(frame_pieces(new).count((k, bad_piece())) == 0);
    }
}

/// Before a report of frame `f` of space `k`, which `pend` holds: what its target's `requires` need.
#[verifier::spinoff_prover]
proof fn lemma_pieces_held(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s: Option<Streams>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    f: SpecFrame,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, tx_view_of(s), np, pend),
        piece_of(f) matches Some(key) ==> pend_of(pend, k).count(key) > 0,
    ensures
        !(k is OneRtt) && crypto_piece_of(f) is Some ==> f->Crypto_offset + f->Crypto_data.len() <= VARINT_MAX
            && (if k is Initial { fi } else { fh }).contains(crypto_piece_of(f)->0),
        s matches Some(a) ==> piece_in_flight(a, f),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    if let Some(key) = piece_of(f) {
        let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
        assert(m.count(key) > 0);
        assert(m.count((key.0, bad_piece())) == 0);
        if let SpecFrame::Crypto { offset, data } = f {
            assert(offset + data.len() <= VARINT_MAX);
        }
        if let SpecFrame::Stream { stream_id, offset, data, .. } = f {
            assert(offset + data.len() <= VARINT_MAX);
            if let Some(a) = s {
                if !a.send_reset(stream_id) {
                    assert(k is OneRtt);
                    assert(m.count(key) == ind(a.tx_flight(stream_id), key.1));
                }
            }
        }
    }
}

/// A reported frame `f` of space `k`: it leaves `pend`; a tracked piece leaves its flight, an orphan's flight is
/// untouched (re-review F5). `fi2`/`fh2` and `s1` are the contexts and streams after the report.
#[verifier::spinoff_prover]
proof fn lemma_pieces_report(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Option<Streams>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
    f: SpecFrame,
    fi2: Set<(u64, u64)>,
    fh2: Set<(u64, u64)>,
    s1: Option<Streams>,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, tx_view_of(s0), np, pend),
        piece_of(f) matches Some(key) ==> pend_of(pend, k).count(key) > 0,
        k is Initial && crypto_piece_of(f) is Some ==> fi2 == fi.remove(crypto_piece_of(f)->0),
        !(k is Initial && crypto_piece_of(f) is Some) ==> fi2 == fi,
        k is Handshake && crypto_piece_of(f) is Some ==> fh2 == fh.remove(crypto_piece_of(f)->0),
        !(k is Handshake && crypto_piece_of(f) is Some) ==> fh2 == fh,
        (s0 is Some) == (s1 is Some),
        s0 matches Some(a) ==> tx_kept_but(a, s1->0, piece_stream(f)) && piece_removed(a, s1->0, f) && forall|j: u64|
            #[trigger] (s1->0).send_reset(j) == a.send_reset(j),
    ensures
        pieces_ok(ri, rh, r1, fi2, fh2, tx_view_of(s1), np, pend_with(pend, k, pend_of(pend, k).sub(ms_of(piece_of(f))))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    let pend2 = pend_with(pend, k, pend_of(pend, k).sub(ms_of(piece_of(f))));
    let mi = rec_pieces(ri).add(pend.i);
    let mh = rec_pieces(rh).add(pend.h);
    let m1 = rec_pieces(r1).add(pend.o);
    let mi2 = rec_pieces(ri).add(pend2.i);
    let mh2 = rec_pieces(rh).add(pend2.h);
    let m12 = rec_pieces(r1).add(pend2.o);
    assert(mi2 =~= if k is Initial { mi.sub(ms_of(piece_of(f))) } else { mi });
    assert(mh2 =~= if k is Handshake { mh.sub(ms_of(piece_of(f))) } else { mh });
    assert(m12 =~= if k is OneRtt { m1.sub(ms_of(piece_of(f))) } else { m1 });
    if let Some(key) = piece_of(f) {
        let m = rec_pieces(recs_of(ri, rh, r1, k)).add(pend_of(pend, k));
        assert(m.count(key) > 0);
        assert(m.count((key.0, bad_piece())) == 0);
        if let SpecFrame::Stream { stream_id, offset, data, .. } = f {
            assert(k is OneRtt);
            if let Some(a) = s0 {
                let b = s1->0;
                if !a.send_reset(stream_id) {
                    assert(m.count(key) == ind(a.tx_flight(stream_id), key.1));
                }
                assert forall|id: u64, p: (u64, u64)| !b.tx_view()(id).0 && p != bad_piece() implies #[trigger] m12.count(
                    (Some(id), p),
                ) == ind(b.tx_view()(id).1, p) by {
                    assert(b.send_reset(id) == a.send_reset(id));
                    assert(m1.count((Some(id), p)) == ind(a.tx_flight(id), p));
                }
            }
        }
    }
    if let Some(a) = s0 {
        let b = s1->0;
        if piece_stream(f) is None {
            assert forall|id: u64, p: (u64, u64)| !b.tx_view()(id).0 && p != bad_piece() implies #[trigger] m12.count(
                (Some(id), p),
            ) == ind(b.tx_view()(id).1, p) by {
                assert(b.send_reset(id) == a.send_reset(id));
                assert(m1.count((Some(id), p)) == ind(a.tx_flight(id), p));
                if k is OneRtt {
                    if let Some(key) = piece_of(f) {
                        assert(key.0 is None);
                    }
                }
            }
        }
    }
}

/// A Streams call outside any window: every stream not reset keeps its flight (`tx_kept_but(.., None)`).
#[verifier::spinoff_prover]
proof fn lemma_pieces_frame(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    s0: Streams,
    s1: Streams,
    np: bool,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, Some(s0.tx_view()), np, pend),
        tx_kept_but(s0, s1, None),
    ensures
        pieces_ok(ri, rh, r1, fi, fh, Some(s1.tx_view()), np, pend),
{
    reveal(pieces_ok);
    let m1 = rec_pieces(r1).add(pend.o);
    assert forall|id: u64, p: (u64, u64)| !s1.tx_view()(id).0 && p != bad_piece() implies #[trigger] m1.count(
        (Some(id), p),
    ) == ind(s1.tx_view()(id).1, p) by {
        assert(s1.send_reset(id) == s0.send_reset(id));
    }
}

/// `on_peer_params`: `streams` becomes `Some` of a fresh `Streams` (no flight, no reset) with `peer_tp` known.
#[verifier::spinoff_prover]
proof fn lemma_pieces_new(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    s: Streams,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, true, pend),
        forall|id: u64| !#[trigger] s.send_reset(id),
        forall|id: u64| #[trigger] s.tx_flight(id) == Set::<(u64, u64)>::empty(),
    ensures
        st is None,
        pieces_ok(ri, rh, r1, fi, fh, Some(s.tx_view()), false, pend),
{
    reveal(pieces_ok);
    let m1 = rec_pieces(r1).add(pend.o);
    assert forall|id: u64, p: (u64, u64)| !s.tx_view()(id).0 && p != bad_piece() implies #[trigger] m1.count(
        (Some(id), p),
    ) == ind(s.tx_view()(id).1, p) by {
        assert(s.tx_flight(id) == Set::<(u64, u64)>::empty());
    }
}

/// `streams` dropped (a close), or `peer_tp` known with `streams` already `None`.
#[verifier::spinoff_prover]
proof fn lemma_pieces_none(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
    ensures
        np ==> st is None,
        pieces_ok(ri, rh, r1, fi, fh, None, np, pend),
{
    reveal(pieces_ok);
}

/// `discard` of space `k` (Initial or Handshake), at a settled point: its records dropped, its context replaced.
#[verifier::spinoff_prover]
proof fn lemma_pieces_drop(
    ri: Seq<SentPacket>,
    rh: Seq<SentPacket>,
    r1: Seq<SentPacket>,
    fi: Set<(u64, u64)>,
    fh: Set<(u64, u64)>,
    st: Option<TxView>,
    np: bool,
    pend: PendPieces,
    k: PacketKind,
)
    requires
        pieces_ok(ri, rh, r1, fi, fh, st, np, pend),
        !(k is OneRtt),
        pend_of(pend, k) == Multiset::<PieceKey>::empty(),
    ensures
        pieces_ok(
            if k is Initial { Seq::empty() } else { ri },
            if k is Handshake { Seq::empty() } else { rh },
            r1,
            if k is Initial { Set::empty() } else { fi },
            if k is Handshake { Set::empty() } else { fh },
            st,
            np,
            pend,
        ),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(pieces_ok);
    reveal(rec_pieces);
    assert(rec_pieces(Seq::<SentPacket>::empty()).add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
}

// =============================================================================
// The connection
// =============================================================================

/// One server connection.
pub struct Connection {
    now: u64,
    hs_path: PathId,
    ids: HandshakeIds,
    local_tp: TransportParams,
    peer_tp: Option<TransportParams>,
    paths: Paths,
    lc: Lifecycle,
    idle: IdleTimer,
    recovery: Recovery,
    recv_i: RecvPns,
    recv_h: RecvPns,
    recv_1: RecvPns,
    sent_i: SentPackets,
    sent_h: SentPackets,
    sent_1: SentPackets,
    live_i: bool,
    live_h: bool,
    /// 1-RTT is live iff `complete`.
    complete: bool,
    crx_i: CryptoStream,
    crx_h: CryptoStream,
    /// Post-handshake CRYPTO: the 4c glue reads it, and any byte is unexpected_message (0x10a).
    crx_1: CryptoStream,
    ctx_i: SendStream,
    ctx_h: SendStream,
    streams: Option<Streams>,
    /// A closed connection's streams, freed a bounded step per `backlog_step` (D13).
    dead: Option<DeadStreams>,
    events: Vec<StreamEvent>,
    local_cids: LocalCids,
    peer_cids: PeerCids,
    cid_updates: Vec<CidUpdate>,
    tokens_registered: Vec<[u8; 16]>,
    hs_done: HsDone,
    probe_i: bool,
    probe_h: bool,
    probe_1: bool,
    spin: bool,
    /// Challenge slices of `rand` used in this call; every pub fn that draws one resets it.
    chal_used: usize,
    /// Only `wf` and `out_log()` read it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    out_log: Ghost<Seq<SpecOutDatagram>>,
    /// The frames the latest `poll_transmit` took from `Streams::poll_frames` (P8).
    #[allow(dead_code)]
    polled: Ghost<Seq<SpecFrame>>,
    /// D10 (b): per space, the pieces polled and not yet recorded, or taken and not yet reported (`pieces_ok`);
    /// empty at every pub call's start and end (`settled`).
    #[allow(dead_code)]
    pend: Ghost<PendPieces>,
}

impl Connection {
    /// Every datagram `poll_transmit` has returned, in order.
    pub closed spec fn out_log(&self) -> Seq<SpecOutDatagram> {
        self.out_log@
    }

    pub closed spec fn recv(&self, k: PacketKind) -> RecvPns {
        match k {
            PacketKind::Initial => self.recv_i,
            PacketKind::Handshake => self.recv_h,
            PacketKind::OneRtt => self.recv_1,
        }
    }

    pub closed spec fn sent(&self, k: PacketKind) -> SentPackets {
        match k {
            PacketKind::Initial => self.sent_i,
            PacketKind::Handshake => self.sent_h,
            PacketKind::OneRtt => self.sent_1,
        }
    }

    pub closed spec fn live(&self, k: PacketKind) -> bool {
        match k {
            PacketKind::Initial => self.live_i,
            PacketKind::Handshake => self.live_h,
            PacketKind::OneRtt => self.complete,
        }
    }

    /// The end of the received CRYPTO data at level `k` (RFC 9001 §4.1.3), kept for Initial
    /// across its discard.
    pub closed spec fn crypto_end_spec(&self, k: PacketKind) -> nat {
        let s = match k {
            PacketKind::Initial => self.crx_i,
            PacketKind::Handshake => self.crx_h,
            PacketKind::OneRtt => self.crx_1,
        };
        (s.base_spec() + s.buf_len_spec()) as nat
    }

    /// Level `k`'s CRYPTO stream.
    spec fn crx_spec(&self, k: PacketKind) -> CryptoStream {
        match k {
            PacketKind::Initial => self.crx_i,
            PacketKind::Handshake => self.crx_h,
            PacketKind::OneRtt => self.crx_1,
        }
    }

    /// How far level `k`'s CRYPTO data has been read (`crypto_read`).
    pub closed spec fn crypto_base_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => self.crx_i.base_spec(),
            PacketKind::Handshake => self.crx_h.base_spec(),
            PacketKind::OneRtt => self.crx_1.base_spec(),
        }
    }

    /// The positions level `k` holds: unread in-order and out-of-order CRYPTO bytes.
    pub closed spec fn crypto_held(&self, k: PacketKind) -> nat {
        self.crx_spec(k).held_spec()
    }

    /// The nodes in level `k`'s teardown slot.
    pub closed spec fn crypto_td(&self, k: PacketKind) -> nat {
        self.crx_spec(k).td_nodes()
    }

    /// Level `k`'s positions held plus its slot's nodes.
    pub closed spec fn crypto_load(&self, k: PacketKind) -> nat {
        self.crx_spec(k).load()
    }

    /// The positions held and the teardown slots' nodes, over the three levels: what `pump_backlog` works off.
    pub closed spec fn crypto_backlog(&self) -> nat {
        backlog3(self.crx_i, self.crx_h, self.crx_1)
    }

    /// D13's measure off the CRYPTO receive levels: the streams' (`Streams::measure`: the delivery backlog and the
    /// sending parts' weighted nodes), a closed connection's dead streams', `max_entries() + 1` while Open (what a
    /// close moves to `dead`, so a close never raises it), and the CRYPTO send contexts' nodes, those in their sets
    /// twice (a key discard's `retire` moves them to the slot).
    pub closed spec fn rx_measure(&self) -> nat {
        self.streams_measure() + self.dead_measure() + self.open_weight() + self.ctx_weight()
    }

    pub closed spec fn streams_measure(&self) -> nat {
        match self.streams {
            Some(s) => s.measure(),
            None => 0,
        }
    }

    pub closed spec fn dead_measure(&self) -> nat {
        match self.dead {
            Some(d) => d.measure(),
            None => 0,
        }
    }

    pub closed spec fn open_weight(&self) -> nat {
        if self.lc.phase_spec() is Open {
            max_entries() + 1
        } else {
            0
        }
    }

    pub closed spec fn ctx_weight(&self) -> nat {
        2 * self.ctx_i.ranges_held() + self.ctx_i.td_nodes() + 2 * self.ctx_h.ranges_held() + self.ctx_h.td_nodes()
    }

    /// What could hold a stream, store or tree outside a teardown slot is empty: no streams, no CRYPTO byte held at any
    /// level, both Initial and Handshake spaces discarded and so their send contexts' sets moved to their slots
    /// (`ctx_done`). With `!td_pending()`, the connection then holds none of them at all (9b2 Task 10b, D13).
    pub closed spec fn closed_retired(&self) -> bool {
        &&& self.streams is None
        &&& forall|k: PacketKind| #[trigger] self.crypto_held(k) == 0
        &&& !self.live_i && !self.live_h
        &&& self.ctx_i.ranges_held() == 0
        &&& self.ctx_h.ranges_held() == 0
    }

    /// A teardown slot holds something: a CRYPTO level's, a CRYPTO send context's, or a closed connection's streams.
    pub closed spec fn td_pending(&self) -> bool {
        ||| self.crypto_td_total() > 0
        ||| self.ctx_i.td_nodes() > 0
        ||| self.ctx_h.td_nodes() > 0
        ||| self.dead is Some
    }

    /// The streams, dead streams and CRYPTO send contexts are as in `o`. Opaque, so `read_open` states it as one atom
    /// (rlimit).
    #[verifier::opaque]
    spec fn same_streams(&self, o: Connection) -> bool {
        &&& self.streams == o.streams
        &&& self.dead == o.dead
        &&& self.ctx_i == o.ctx_i
        &&& self.ctx_h == o.ctx_h
    }

    /// The streams with an entry, 0 once the streams are gone: an ACK's removals are charged against them (9b2 Task
    /// 10d item 5).
    pub closed spec fn n_live(&self) -> nat {
        match self.streams {
            Some(s) => s.n_entries(),
            None => 0,
        }
    }

    /// At most `max_entries()` streams have an entry.
    proof fn lemma_n_live(&self)
        requires
            self.wf(),
        ensures
            self.n_live() <= max_entries(),
    {
        reveal(parts::wf_streams);
        if let Some(s) = self.streams {
            assert(self.wf_streams());
            s.lemma_n_entries();
        }
    }

    /// Some stream has bytes or the FIN left to deliver (D13).
    pub closed spec fn stream_backlog(&self) -> bool {
        match self.streams {
            Some(s) => s.stream_backlog_spec(),
            None => false,
        }
    }

    /// The measure: bounded (`rx_cap`), positive while any stream is queued, and stream backlog only while open.
    pub proof fn lemma_rx_measure(&self)
        requires
            self.wf(),
        ensures
            self.rx_measure() <= rx_cap(),
            self.stream_backlog() ==> self.rx_measure() > 0,
            self.stream_backlog() ==> self.phase_spec() is Open,
    {
        reveal(parts::wf_streams); reveal(parts::wf_parts);
        let cap_q = rx_cap_q();
        let cap_d = rx_cap_d();
        assert(max_entries() * (2058 * kw()) <= max_entries() * (1 + 2058 * kw()) + 1) by (nonlinear_arith);
        assert(max_entries() * (1 + 2058 * kw()) + 1 >= 0) by (nonlinear_arith);
        if let Some(s) = self.streams {
            s.lemma_measure();
            assert(self.dead is None);
            assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
        } else if let Some(d) = self.dead {
            d.lemma_measure();
            assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
        }
        self.ctx_i.lemma_weight_max();
        self.ctx_h.lemma_weight_max();
        assert(self.ctx_weight() <= 2 * rx_cap_c());
        assert(self.open_weight() <= max_entries() + 1);
        assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
    }

    /// `stream_backlog`. O(1).
    pub fn has_stream_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.stream_backlog(),
    {
        proof { reveal(parts::wf_streams); }
        match &self.streams {
            Some(s) => s.stream_backlog(),
            None => false,
        }
    }

    /// The nodes in the three teardown slots.
    pub closed spec fn crypto_td_total(&self) -> nat {
        self.crx_i.td_nodes() + self.crx_h.td_nodes() + self.crx_1.td_nodes()
    }

    /// The end of level `k`'s in-order CRYPTO data (`crypto_contiguous`).
    pub closed spec fn crypto_contiguous_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => crypto_contiguous(self.crx_i),
            PacketKind::Handshake => crypto_contiguous(self.crx_h),
            PacketKind::OneRtt => crypto_contiguous(self.crx_1),
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# *  If the packet is from a previously installed encryption level, it
    //# MUST NOT contain data that extends past the end of previously
    //# received data in that flow.
    /// Byte `p` of level `k`'s CRYPTO stream arrived in a CRYPTO frame. The Initial record
    /// survives the space's discard (`CryptoStream::restart`).
    pub closed spec fn crypto_received(&self, k: PacketKind, p: nat) -> bool {
        match k {
            PacketKind::Initial => self.crx_i.received(p),
            PacketKind::Handshake => self.crx_h.received(p),
            PacketKind::OneRtt => self.crx_1.received(p),
        }
    }

    /// The Initial CRYPTO read offset has not gone back since `o`: with `crypto_read`'s drain,
    /// what quictls reads when TLS leaves Initial stays read (RFC 9001 §4.1.3). Nor has the
    /// handshake's completion been undone. Nor have the peer's transport parameters appeared:
    /// only `on_peer_params` sets them (it ensures `crypto_kept_base`).
    pub closed spec fn crypto_kept(&self, o: Connection) -> bool {
        self.crypto_kept_g(o, 0)
    }

    /// `crypto_kept`, but the positions held may grow by `g` at each level and in all (a datagram's CRYPTO
    /// frames, `g` their bytes).
    pub closed spec fn crypto_kept_g(&self, o: Connection, g: nat) -> bool {
        &&& self.crypto_kept_bg(o, None, g)
        &&& self.peer_tp is Some ==> o.peer_tp is Some
    }

    /// `crypto_kept` without the transport-parameters frame.
    pub closed spec fn crypto_kept_base(&self, o: Connection) -> bool {
        self.crypto_kept_but(o, None)
    }

    /// The frame of `crypto_kept_base`, but level `skip`'s read offset may move (`crypto_read`):
    /// the Initial offset and end do not go back, the Initial history only grows, completion is
    /// not undone, the connection does not reopen, no space comes back, and while open the read
    /// offset of a live Initial or Handshake space other than `skip` stays where it was.
    pub closed spec fn crypto_kept_but(&self, o: Connection, skip: Option<PacketKind>) -> bool {
        self.crypto_kept_bg(o, skip, 0)
    }

    /// `crypto_kept_but`, the positions held growing by at most `g` at each level, and the positions held plus
    /// the teardown slots' nodes by at most `g` in all.
    pub closed spec fn crypto_kept_bg(&self, o: Connection, skip: Option<PacketKind>, g: nat) -> bool {
        &&& self.crx_i.held_spec() <= o.crx_i.held_spec() + g
        &&& self.crx_h.held_spec() <= o.crx_h.held_spec() + g
        &&& self.crx_1.held_spec() <= o.crx_1.held_spec() + g
        &&& self.crypto_backlog() <= o.crypto_backlog() + g
        // Per level, positions held plus slot nodes grow by at most `g`, and only where frames still arrive
        // (`crypto_open_level`).
        &&& self.crx_i.load() <= o.crx_i.load() + g
        &&& self.crx_h.load() <= o.crx_h.load() + g
        &&& self.crx_1.load() <= o.crx_1.load() + g
        &&& g > 0 && !(o.lc.phase_spec() is Open && o.live_i) ==> self.crx_i.load() <= o.crx_i.load()
        &&& g > 0 && !(o.lc.phase_spec() is Open && o.live_h) ==> self.crx_h.load() <= o.crx_h.load()
        &&& g > 0 && !(o.lc.phase_spec() is Open) ==> self.crx_1.load() <= o.crx_1.load()
        &&& self.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial)
        &&& self.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial)
        &&& o.complete ==> self.complete
        &&& forall|p: nat| #[trigger] o.crx_i.received(p) ==> self.crx_i.received(p)
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
        &&& self.live_i ==> o.live_i
        &&& self.live_h ==> o.live_h
        &&& skip != Some(PacketKind::Initial) && self.lc.phase_spec() is Open && self.live_i ==> self.crx_i.base_spec()
            == o.crx_i.base_spec()
        &&& skip != Some(PacketKind::Handshake) && self.lc.phase_spec() is Open && self.live_h ==> self.crx_h.base_spec()
            == o.crx_h.base_spec()
    }

    /// The three CRYPTO streams, and the handshake's completion, are as in `o`; no transport
    /// parameters appeared.
    pub closed spec fn crypto_same(&self, o: Connection) -> bool {
        &&& self.crx_i == o.crx_i
        &&& self.crx_h == o.crx_h
        &&& self.crx_1 == o.crx_1
        &&& self.complete == o.complete
        &&& self.peer_tp is Some ==> o.peer_tp is Some
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
    }

    /// A level whose space is discarded or not yet live holds no unread in-order byte: its packets
    /// never reach `on_crypto_frame`. After completion Initial and Handshake are discarded.
    pub proof fn lemma_dead_drained(c: Connection)
        requires
            c.wf(),
        ensures
            forall|k: PacketKind| !c.live(k) ==> #[trigger] crypto_drained(c, k),
            c.live(PacketKind::OneRtt) ==> !c.live(PacketKind::Initial) && !c.live(PacketKind::Handshake),
            // A discarded Initial space buffers nothing: its read offset is its end.
            !c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == c.crypto_end_spec(PacketKind::Initial),
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
    }

    pub proof fn lemma_crypto_kept_refl(c: Connection)
        ensures
            c.crypto_kept(c),
    {
    }

    pub proof fn lemma_crypto_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            b.crypto_kept(a),
            c.crypto_kept(b),
        ensures
            c.crypto_kept(a),
    {
    }

    /// `crypto_kept` is `crypto_kept_g` with no growth.
    pub proof fn lemma_crypto_kept_g_zero(c: Connection, o: Connection)
        ensures
            c.crypto_kept_g(o, 0) == c.crypto_kept(o),
    {
    }

    pub proof fn lemma_crypto_kept_g_refl(c: Connection, g: nat)
        ensures
            c.crypto_kept_g(c, g),
    {
    }

    /// `crypto_kept_g` composes, the growths adding up.
    pub proof fn lemma_crypto_kept_g_trans(a: Connection, b: Connection, c: Connection, g1: nat, g2: nat)
        requires
            b.crypto_kept_g(a, g1),
            c.crypto_kept_g(b, g2),
        ensures
            c.crypto_kept_g(a, g1 + g2),
    {
    }

    /// `crypto_kept_g` for a larger growth.
    pub proof fn lemma_crypto_kept_g_mono(c: Connection, o: Connection, g1: nat, g2: nat)
        requires
            c.crypto_kept_g(o, g1),
            g1 <= g2,
        ensures
            c.crypto_kept_g(o, g2),
    {
    }

    /// `CryptoStream::wf`'s memory bound per level: the read offset is at most the contiguous end, and a level holds
    /// at most `MAX_CRYPTO_BUFFER` positions past its unread in-order bytes, so a drained one at most that.
    pub proof fn lemma_held_facts(c: Connection)
        requires
            c.wf(),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k),
            forall|k: PacketKind|
                #[trigger] c.crypto_held(k) <= c.crypto_contiguous_spec(k) - c.crypto_base_spec(k) + MAX_CRYPTO_BUFFER,
            forall|k: PacketKind| crypto_drained(c, k) ==> #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER,
            // D6's slot rule: a level still taking frames has an empty slot; a non-empty slot, an empty store.
            forall|k: PacketKind| #[trigger] crypto_open_level(c, k) ==> c.crypto_td(k) == 0,
            forall|k: PacketKind| #[trigger] c.crypto_td(k) > 0 ==> c.crypto_held(k) == 0,
            forall|k: PacketKind| #[trigger] c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k),
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        c.crx_i.lemma_load();
        c.crx_h.lemma_load();
        c.crx_1.lemma_load();
        assert forall|k: PacketKind| #[trigger] crypto_open_level(c, k) implies c.crypto_td(k) == 0 by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_td(k) > 0 implies c.crypto_held(k) == 0 by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        c.crx_i.lemma_wf();
        c.crx_h.lemma_wf();
        c.crx_1.lemma_wf();
        assert forall|k: PacketKind| #[trigger] c.crypto_held(k) <= c.crypto_contiguous_spec(k) - c.crypto_base_spec(k)
            + MAX_CRYPTO_BUFFER by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// The positions held and the slots' nodes, level by level.
    pub proof fn lemma_backlog_split(c: Connection)
        ensures
            c.crypto_backlog() == c.crypto_held(PacketKind::Initial) + c.crypto_held(PacketKind::Handshake)
                + c.crypto_held(PacketKind::OneRtt) + c.crypto_td_total(),
    {
        lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
    }

    /// Each level holds at most what the levels hold with their slots.
    pub proof fn lemma_held_le_backlog(c: Connection)
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= c.crypto_backlog(),
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= c.crypto_backlog(),
    {
        lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
        c.crx_i.lemma_load();
        c.crx_h.lemma_load();
        c.crx_1.lemma_load();
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= c.crypto_backlog() by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// What `crypto_kept_g` says, in terms quictls can read: `crypto_kept_elim`'s frame, the positions held
    /// growing by at most `g` at each level and, with the teardown slots, in all.
    pub proof fn lemma_crypto_kept_g_elim(c: Connection, o: Connection, g: nat)
        requires
            c.crypto_kept_g(o, g),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) + (if crypto_open_level(o, k) {
                g
            } else {
                0
            }),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k) + g,
            c.crypto_backlog() <= o.crypto_backlog() + g,
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            c.peer_tp_known_spec() ==> o.peer_tp_known_spec(),
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == o.crypto_base_spec(
                PacketKind::Initial,
            ),
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake)
                == o.crypto_base_spec(PacketKind::Handshake),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) + (if crypto_open_level(o, k) {
            g
        } else {
            0
        }) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub proof fn lemma_crypto_kept_to_base(c: Connection, o: Connection)
        requires
            c.crypto_kept(o),
        ensures
            c.crypto_kept_base(o),
    {
    }

    pub proof fn lemma_crypto_kept_base_elim(c: Connection, o: Connection)
        requires
            c.crypto_kept_base(o),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k),
            c.crypto_backlog() <= o.crypto_backlog(),
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == o.crypto_base_spec(
                PacketKind::Initial,
            ),
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake)
                == o.crypto_base_spec(PacketKind::Handshake),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// What `crypto_kept_but` says, in terms quictls can read.
    pub proof fn lemma_crypto_kept_but_elim(c: Connection, o: Connection, skip: Option<PacketKind>)
        requires
            c.crypto_kept_but(o, skip),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k),
            c.crypto_backlog() <= o.crypto_backlog(),
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            skip != Some(PacketKind::Initial) && c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(
                PacketKind::Initial,
            ) == o.crypto_base_spec(PacketKind::Initial),
            skip != Some(PacketKind::Handshake) && c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(
                PacketKind::Handshake,
            ) == o.crypto_base_spec(PacketKind::Handshake),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub proof fn lemma_crypto_kept_elim(c: Connection, o: Connection)
        requires
            c.crypto_kept(o),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k),
            c.crypto_backlog() <= o.crypto_backlog(),
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            c.peer_tp_known_spec() ==> o.peer_tp_known_spec(),
            // RFC 9001 §4.1.3's "previously received data" only grows.
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == o.crypto_base_spec(
                PacketKind::Initial,
            ),
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake)
                == o.crypto_base_spec(PacketKind::Handshake),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// The client's original Destination Connection ID.
    pub closed spec fn odcid_spec(&self) -> Seq<u8> {
        self.ids@.odcid
    }

    pub closed spec fn phase_spec(&self) -> Phase {
        self.lc.phase_spec()
    }

    /// The close being sent: application or transport, code, reason.
    pub closed spec fn close_spec(&self) -> Option<(bool, u64, Seq<u8>)> {
        self.lc.close_spec()
    }

    /// The Source Connection ID of the client's first Initial.
    pub closed spec fn client_scid_spec(&self) -> Seq<u8> {
        self.ids@.client_scid
    }

    /// TLS has delivered the client's transport parameters and they were accepted.
    pub closed spec fn peer_tp_known_spec(&self) -> bool {
        self.peer_tp is Some
    }

    pub closed spec fn events_spec(&self) -> Seq<StreamEvent> {
        self.events@
    }

    pub closed spec fn updates_spec(&self) -> Seq<CidUpdate> {
        self.cid_updates@
    }

    pub closed spec fn registered(&self) -> Seq<[u8; 16]> {
        self.tokens_registered@
    }

    /// `tokens_registered`, as a set, is `peer_cids.used_tokens()`, and within the cap.
    pub closed spec fn tokens_in_sync(&self) -> bool {
        &&& self.tokens_registered@.len() <= PEER_CID_CAP
        &&& forall|t: [u8; 16]|
            #![trigger self.tokens_registered@.contains(t)]
            #![trigger reset_match(self.peer_cids.entries(), t@)]
            self.tokens_registered@.contains(t) <==> reset_match(self.peer_cids.entries(), t@)
    }

    /// `parts::wf_parts` of this state's fields.
    closed spec fn wf_parts(&self) -> bool {
        parts::wf_parts(
            self.ids,
            self.paths,
            self.lc,
            self.recovery,
            self.recv_i,
            self.recv_h,
            self.recv_1,
            self.sent_i,
            self.sent_h,
            self.sent_1,
            self.crx_i,
            self.crx_h,
            self.crx_1,
            self.live_i,
            self.live_h,
            self.complete,
            self.ctx_i,
            self.ctx_h,
            self.local_cids,
            self.peer_cids,
            self.local_tp,
            self.peer_tp,
            self.streams,
            self.chal_used,
            self.hs_path,
            self.cid_updates@,
        )
    }

    closed spec fn wf_streams(&self) -> bool {
        parts::wf_streams(self.streams, self.dead, self.lc)
    }

    closed spec fn wf_amp(&self) -> bool {
        parts::wf_amp(self.paths, self.out_log@)
    }

    closed spec fn wf_pn(&self) -> bool {
        parts::wf_pn(self.out_log@, self.sent_i, self.sent_h, self.sent_1)
    }

    closed spec fn wf_log_paths(&self) -> bool {
        parts::wf_log_paths(self.out_log@, self.paths)
    }

    closed spec fn wf_dcids(&self) -> bool {
        parts::wf_dcids(self.paths, self.peer_cids)
    }

    closed spec fn wf_pieces(&self) -> bool {
        self.pieces_with(self.pend@)
    }

    /// `pieces_ok` of this state's views with `pend` replaced by `p`.
    closed spec fn pieces_with(&self, p: PendPieces) -> bool {
        parts::wf_pieces(self.sent_i, self.sent_h, self.sent_1, self.ctx_i, self.ctx_h, self.streams, self.peer_tp, p)
    }

    /// `wf` but for `pieces_ok`.
    closed spec fn wf_core(&self) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_dcids()
    }

    /// Sets `pend`, a step of a window: nothing else changes (split for the rlimit).
    #[verifier::spinoff_prover]
    fn set_pend(&mut self, Ghost(p): Ghost<PendPieces>)
        requires
            old(self).wf_core(),
            old(self).pieces_with(p),
        ensures
            *final(self) == (Connection { pend: Ghost(p), ..*old(self) }),
            final(self).wf(),
    {
        self.pend = Ghost(p);
    }

/// `crypto_frame`'s poll of space `k`: the context's flight and `pend` gained frame `g`'s piece.
    #[verifier::spinoff_prover]
    proof fn lemma_crypto_poll(c0: Connection, c1: Connection, k: PacketKind, g: SpecFrame, np: PendPieces)
        requires
            c0.wf_pieces(),
            !(k is OneRtt),
            c1.sent_i == c0.sent_i,
            c1.sent_h == c0.sent_h,
            c1.sent_1 == c0.sent_1,
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            k is Initial ==> c1.ctx_h == c0.ctx_h,
            k is Handshake ==> c1.ctx_i == c0.ctx_i,
            g matches SpecFrame::Crypto { offset, data } && offset + data.len() <= VARINT_MAX && ({
                let f0 = if k is Initial { c0.ctx_i.flight_spec() } else { c0.ctx_h.flight_spec() };
                let f1 = if k is Initial { c1.ctx_i.flight_spec() } else { c1.ctx_h.flight_spec() };
                &&& data.len() == 0 ==> f1 == f0
                &&& data.len() > 0 ==> f1 == f0.insert((offset, (offset + data.len()) as u64)) && !f0.contains(
                    (offset, (offset + data.len()) as u64),
                )
            }),
            c1.pend@ == c0.pend@,
            np == pend_with(c0.pend@, k, pend_of(c0.pend@, k).add(ms_of(piece_of(g)))),
        ensures
            c1.pieces_with(np),
    {
        reveal(parts::wf_pieces);
        if let SpecFrame::Crypto { offset, data } = g {
            if data.len() > 0 {
                lemma_pieces_poll(
                    c0.sent_i.inflight_spec(),
                    c0.sent_h.inflight_spec(),
                    c0.sent_1.inflight_spec(),
                    c0.ctx_i.flight_spec(),
                    c0.ctx_h.flight_spec(),
                    tx_view_of(c0.streams),
                    c0.peer_tp is None,
                    c0.pend@,
                    k,
                    offset,
                    data.len(),
                );
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            } else {
                assert(ms_of(piece_of(g)) == Multiset::<PieceKey>::empty());
                assert(pend_of(c0.pend@, k).add(Multiset::<PieceKey>::empty()) =~= pend_of(c0.pend@, k)) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                }
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }

/// `stream_frames`' poll: the streams' flights and `pend` gained the pieces of `out1` past `out0`.
    #[verifier::spinoff_prover]
    proof fn lemma_stream_poll(c0: Connection, c1: Connection, out0: Seq<Frame>, out1: Seq<Frame>, np: PendPieces)
        requires
            c0.wf_pieces(),
            c0.streams is Some,
            c1.streams is Some,
            c1.sent_i == c0.sent_i,
            c1.sent_h == c0.sent_h,
            c1.sent_1 == c0.sent_1,
            c1.ctx_i == c0.ctx_i,
            c1.ctx_h == c0.ctx_h,
            c1.peer_tp == c0.peer_tp,
            out0.len() <= out1.len(),
            out1.subrange(0, out0.len() as int) == out0,
            tx_gained(c0.streams->0, c1.streams->0, frames_view(out1.skip(out0.len() as int))),
            forall|j: u64| #[trigger] (c1.streams->0).send_reset(j) == (c0.streams->0).send_reset(j),
            np == pend_with(c0.pend@, PacketKind::OneRtt, c0.pend@.o.add(frame_pieces(frames_view(out1.skip(out0.len() as int))))),
        ensures
            c1.pieces_with(np),
            tracks(frames_view(out0), frames_view(out1), c0.pend@.o, np.o),
    {
        reveal(parts::wf_pieces);
        let new = frames_view(out1.skip(out0.len() as int));
        assert forall|i: int| 0 <= i < out0.len() implies #[trigger] out1[i] == out0[i] by {
            assert(out1.subrange(0, out0.len() as int)[i] == out1[i]);
        }
        assert(frames_view(out1) =~= frames_view(out0) + new);
        lemma_tracks_append(frames_view(out0), new, c0.pend@.o);
        lemma_pieces_poll_stream(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams->0,
            c1.streams->0,
            c0.peer_tp is None,
            c0.pend@,
            new,
        );
    }

/// `commit_record`: space `k`'s record of a packet whose frames' pieces were all of `pend`; nothing pending after.
    #[verifier::spinoff_prover]
    proof fn lemma_commit_pieces(c0: Connection, c1: Connection, k: PacketKind, rec: SentPacket, frames: Seq<SpecFrame>)
        requires
            c0.wf_pieces(),
            pend_of(c0.pend@, k) == frame_pieces(frames),
            pend_kept_but(pend_empty(), c0.pend@, k),
            rec@.frames == retained(frames),
            c1.sent(k).inflight_spec() == c0.sent(k).inflight_spec().push(rec),
            forall|j: PacketKind| j != k ==> #[trigger] c1.sent(j) == c0.sent(j),
            c1.ctx_i == c0.ctx_i,
            c1.ctx_h == c0.ctx_h,
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
        ensures
            c1.pieces_with(pend_empty()),
    {
        reveal(parts::wf_pieces);
        lemma_pend_settled(c0.pend@, k);
        assert(c0.pend@ == pend_with(pend_empty(), k, frame_pieces(frames))) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        lemma_pieces_record(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c0.peer_tp is None,
            c0.pend@,
            k,
            rec,
            frames,
        );
        match k {
            PacketKind::Initial => {
                assert(c1.sent(PacketKind::Handshake) == c0.sent(PacketKind::Handshake));
                assert(c1.sent(PacketKind::OneRtt) == c0.sent(PacketKind::OneRtt));
            },
            PacketKind::Handshake => {
                assert(c1.sent(PacketKind::Initial) == c0.sent(PacketKind::Initial));
                assert(c1.sent(PacketKind::OneRtt) == c0.sent(PacketKind::OneRtt));
            },
            PacketKind::OneRtt => {
                assert(c1.sent(PacketKind::Initial) == c0.sent(PacketKind::Initial));
                assert(c1.sent(PacketKind::Handshake) == c0.sent(PacketKind::Handshake));
            },
        }
    }

/// Before reporting frame `f` of space `k`, which `pend` holds: its target's `requires`.
    #[verifier::spinoff_prover]
    proof fn lemma_report_held(c0: Connection, k: PacketKind, f: SpecFrame)
        requires
            c0.wf_parts(),
            c0.wf_pieces(),
            piece_of(f) matches Some(key) ==> pend_of(c0.pend@, k).count(key) > 0,
        ensures
            !(k is OneRtt) && crypto_piece_of(f) is Some ==> ({
                let x = if k is Initial { c0.ctx_i } else { c0.ctx_h };
                &&& x.in_flight(f->Crypto_offset, f->Crypto_data.len() as u64)
                &&& x.state() is Send || x.state() is DataSent
            }),
            c0.streams matches Some(a) ==> piece_in_flight(a, f),
    {
        reveal(parts::wf_pieces); reveal(parts::wf_parts);
        lemma_pieces_held(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams,
            c0.peer_tp is None,
            c0.pend@,
            k,
            f,
        );
        if !(k is OneRtt) && crypto_piece_of(f) is Some {
            let x = if k is Initial { c0.ctx_i } else { c0.ctx_h };
            x.lemma_wf();
            x.lemma_flight_idle();
            x.lemma_in_flight(f->Crypto_offset, f->Crypto_data.len() as u64);
        }
    }

    /// A reported frame `f` of space `k` left `pend`: `pieces_ok` with `np` (re-review F5's orphans included).
    #[verifier::spinoff_prover]
    proof fn lemma_report_conn(c0: Connection, c1: Connection, k: PacketKind, f: SpecFrame, np: PendPieces)
        requires
            c0.wf_pieces(),
            piece_of(f) matches Some(key) ==> pend_of(c0.pend@, k).count(key) > 0,
            c1.sent_i == c0.sent_i,
            c1.sent_h == c0.sent_h,
            c1.sent_1 == c0.sent_1,
            c1.peer_tp == c0.peer_tp,
            k is Initial && crypto_piece_of(f) is Some ==> c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec().remove(
                crypto_piece_of(f)->0,
            ),
            !(k is Initial && crypto_piece_of(f) is Some) ==> c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            k is Handshake && crypto_piece_of(f) is Some ==> c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec().remove(
                crypto_piece_of(f)->0,
            ),
            !(k is Handshake && crypto_piece_of(f) is Some) ==> c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            (c0.streams is Some) == (c1.streams is Some),
            c0.streams matches Some(a) ==> tx_kept_but(a, c1.streams->0, piece_stream(f)) && piece_removed(
                a,
                c1.streams->0,
                f,
            ) && forall|j: u64| #[trigger] (c1.streams->0).send_reset(j) == a.send_reset(j),
            np == pend_with(c0.pend@, k, pend_of(c0.pend@, k).sub(ms_of(piece_of(f)))),
        ensures
            c1.pieces_with(np),
    {
        reveal(parts::wf_pieces);
        lemma_pieces_report(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams,
            c0.peer_tp is None,
            c0.pend@,
            k,
            f,
            c1.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec(),
            c1.streams,
        );
    }

/// Records of space `k` taken in bulk (`on_ack`, `drain_inflight`): `out`'s pieces join `pend`.
    #[verifier::spinoff_prover]
    proof fn lemma_take_conn(c0: Connection, c1: Connection, k: PacketKind, out: Seq<SentPacket>, np: PendPieces)
        requires
            c0.wf_pieces(),
            rec_pieces(c0.sent(k).inflight_spec()) == rec_pieces(out).add(rec_pieces(c1.sent(k).inflight_spec())),
            forall|j: PacketKind| j != k ==> #[trigger] c1.sent(j).inflight_spec() == c0.sent(j).inflight_spec(),
            c1.ctx_i == c0.ctx_i,
            c1.ctx_h == c0.ctx_h,
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            np == pend_with(c0.pend@, k, pend_of(c0.pend@, k).add(rec_pieces(out))),
        ensures
            c1.pieces_with(np),
    {
        reveal(parts::wf_pieces);
        match k {
            PacketKind::Initial => {
                assert(c1.sent(PacketKind::Handshake).inflight_spec() == c0.sent(PacketKind::Handshake).inflight_spec());
                assert(c1.sent(PacketKind::OneRtt).inflight_spec() == c0.sent(PacketKind::OneRtt).inflight_spec());
            },
            PacketKind::Handshake => {
                assert(c1.sent(PacketKind::Initial).inflight_spec() == c0.sent(PacketKind::Initial).inflight_spec());
                assert(c1.sent(PacketKind::OneRtt).inflight_spec() == c0.sent(PacketKind::OneRtt).inflight_spec());
            },
            PacketKind::OneRtt => {
                assert(c1.sent(PacketKind::Initial).inflight_spec() == c0.sent(PacketKind::Initial).inflight_spec());
                assert(c1.sent(PacketKind::Handshake).inflight_spec() == c0.sent(PacketKind::Handshake).inflight_spec());
            },
        }
        lemma_pieces_take(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c0.peer_tp is None,
            c0.pend@,
            k,
            out,
            c1.sent(k).inflight_spec(),
        );
    }

/// `discard` of space `k` at a settled point: its records and its context's flight both empty.
    #[verifier::spinoff_prover]
    proof fn lemma_drop_conn(c0: Connection, c1: Connection, k: PacketKind)
        requires
            c0.wf_pieces(),
            c0.settled(),
            !(k is OneRtt),
            c1.sent(k).inflight_spec() == Seq::<SentPacket>::empty(),
            forall|j: PacketKind| j != k ==> #[trigger] c1.sent(j).inflight_spec() == c0.sent(j).inflight_spec(),
            k is Initial ==> c1.ctx_i.flight_spec() == Set::<(u64, u64)>::empty() && c1.ctx_h == c0.ctx_h,
            k is Handshake ==> c1.ctx_h.flight_spec() == Set::<(u64, u64)>::empty() && c1.ctx_i == c0.ctx_i,
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            c1.pend == c0.pend,
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
        lemma_pieces_drop(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c0.peer_tp is None,
            c0.pend@,
            k,
        );
        match k {
            PacketKind::Initial => {
                assert(c1.sent(PacketKind::Handshake).inflight_spec() == c0.sent(PacketKind::Handshake).inflight_spec());
                assert(c1.sent(PacketKind::OneRtt).inflight_spec() == c0.sent(PacketKind::OneRtt).inflight_spec());
            },
            PacketKind::Handshake => {
                assert(c1.sent(PacketKind::Initial).inflight_spec() == c0.sent(PacketKind::Initial).inflight_spec());
                assert(c1.sent(PacketKind::OneRtt).inflight_spec() == c0.sent(PacketKind::OneRtt).inflight_spec());
            },
            PacketKind::OneRtt => {},
        }
    }

/// `streams` dropped, or changed by a Streams call outside any window (`tx_kept_but(.., None)`); every other view
    /// equal (re-review F1).
    #[verifier::spinoff_prover]
    proof fn lemma_streams_conn(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c1.sent_i == c0.sent_i,
            c1.sent_h == c0.sent_h,
            c1.sent_1 == c0.sent_1,
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.peer_tp == c0.peer_tp,
            c1.pend == c0.pend,
            c1.streams is None || (c0.streams is Some && c1.streams is Some && tx_kept_but(
                c0.streams->0,
                c1.streams->0,
                None,
            )),
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
        let ri = c0.sent_i.inflight_spec();
        let rh = c0.sent_h.inflight_spec();
        let r1 = c0.sent_1.inflight_spec();
        let fi = c0.ctx_i.flight_spec();
        let fh = c0.ctx_h.flight_spec();
        if c1.streams is None {
            lemma_pieces_none(ri, rh, r1, fi, fh, tx_view_of(c0.streams), c0.peer_tp is None, c0.pend@);
        } else {
            lemma_pieces_frame(ri, rh, r1, fi, fh, c0.streams->0, c1.streams->0, c0.peer_tp is None, c0.pend@);
        }
    }

    /// `on_peer_params`: `streams` is a fresh `Streams` and `peer_tp` known, where both were `None` (re-review F3).
    #[verifier::spinoff_prover]
    proof fn lemma_new_conn(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c0.peer_tp is None,
            c1.peer_tp is Some,
            c1.streams matches Some(s) && (forall|id: u64| !#[trigger] s.send_reset(id)) && (forall|id: u64|
                #[trigger] s.tx_flight(id) == Set::<(u64, u64)>::empty()),
            c1.sent_i == c0.sent_i,
            c1.sent_h == c0.sent_h,
            c1.sent_1 == c0.sent_1,
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.pend == c0.pend,
        ensures
            c1.wf_pieces(),
            c0.streams is None,
    {
        reveal(parts::wf_pieces);
        lemma_pieces_new(
            c0.sent_i.inflight_spec(),
            c0.sent_h.inflight_spec(),
            c0.sent_1.inflight_spec(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c1.streams->0,
            c0.pend@,
        );
    }

/// Every view `pieces_ok` reads, and `pend`, unchanged: it carries over (for fns that hide `wf_pieces`).
    #[verifier::spinoff_prover]
    proof fn lemma_views_same(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c1.sent_i.inflight_spec() == c0.sent_i.inflight_spec(),
            c1.sent_h.inflight_spec() == c0.sent_h.inflight_spec(),
            c1.sent_1.inflight_spec() == c0.sent_1.inflight_spec(),
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            c1.pend == c0.pend,
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
    }

    /// The conjunction of the opaque parts (design §8.1 form C): open to `conn` and its child modules, where an op that
    /// leaves a part's fields alone keeps it by argument equality; outside `conn` the fields are private, so it is closed.
    pub open(self) spec fn wf(&self) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_dcids()
        &&& self.wf_pieces()
    }

    /// No piece pending: every poll recorded, every taken record's frames reported (D10 (b)). Not in `wf`, which
    /// the window fns need with `pend` non-empty; every pub fn requires and ensures it, and every holder of a
    /// `Connection` across calls carries it (`H3Server::wf`, pipeline.rs; re-review F4).
    pub closed spec fn settled(&self) -> bool {
        self.pend@ == pend_empty()
    }

    // -------------------------------------------------------------------------
    // Reading and re-establishing parts (design §8.1 form C): a part's body is in a fn's context only where that fn
    // reveals it or calls one of these.
    // -------------------------------------------------------------------------

    /// `wf_parts`'s body, for the fns that read several of its conjuncts.
    proof fn lemma_parts_facts(c: Connection)
        requires
            c.wf_parts(),
        ensures
            c.ids.wf(),
            c.paths.wf(),
            c.lc.wf(),
            c.recovery.wf(),
            c.recv_i.wf() && c.recv_i.kind_spec() is Initial,
            c.recv_h.wf() && c.recv_h.kind_spec() is Handshake,
            c.recv_1.wf() && c.recv_1.kind_spec() is OneRtt,
            c.sent_i.wf(),
            c.sent_h.wf(),
            c.sent_1.wf(),
            crate::crx::crx_ok(c.crx_i, c.crx_h, c.crx_1, c.live_i, c.live_h, c.complete, c.lc.phase_spec() is Open),
            c.ctx_i.wf(),
            c.ctx_h.wf(),
            ctxs_done(c.ctx_i, c.live_i, c.ctx_h, c.live_h),
            c.local_cids.wf(),
            c.peer_cids.wf(),
            local_tp_ok(c.local_tp@),
            server_tp_wf(c.local_tp@),
            c.peer_tp matches Some(t) ==> peer_tp_wf(t@),
            c.complete ==> (c.peer_tp is Some && c.streams is Some) || !(c.lc.phase_spec() is Open),
            c.complete ==> !c.live_i && !c.live_h,
            c.chal_used <= 4,
            c.sent_i.inflight_spec().len() + c.sent_h.inflight_spec().len() + c.sent_1.inflight_spec().len() <= MAX_INFLIGHT,
            c.paths.has(c.hs_path),
            cids_only(c.cid_updates@),
    {
        reveal(parts::wf_parts);
    }

    /// `wf_parts`'s bound on the packets in flight, for `poll_transmit`'s ensures.
    proof fn lemma_parts_inflight(c: Connection)
        requires
            c.wf_parts(),
        ensures
            c.sent_i.inflight_spec().len() + c.sent_h.inflight_spec().len() + c.sent_1.inflight_spec().len()
                <= MAX_INFLIGHT,
    {
        reveal(parts::wf_parts);
    }

    /// `wf_streams`'s body, for the ops that read it.
    proof fn lemma_streams_facts(c: Connection)
        requires
            c.wf_streams(),
        ensures
            c.streams matches Some(s) ==> s.wf() && !s.failed_spec() && c.lc.phase_spec() is Open,
            !(c.lc.phase_spec() is Open) ==> c.streams is None,
            c.dead matches Some(d) ==> d.wf() && !(c.lc.phase_spec() is Open),
    {
        reveal(parts::wf_streams);
    }

    /// `close`, `on_reset_candidate` and `poll_transmit`'s silent close: the phase leaves Open (or stays out of it),
    /// the streams go to `dead`.
    #[verifier::spinoff_prover]
    proof fn close_preserves_wf_parts(o: Connection, n: Connection)
        requires
            o.wf_parts(),
            n == (Connection { now: n.now, lc: n.lc, streams: None, dead: n.dead, polled: n.polled, ..o }),
            n.lc.wf(),
            !(n.lc.phase_spec() is Open),
        ensures
            n.wf_parts(),
    {
        reveal(parts::wf_parts);
    }

    #[verifier::spinoff_prover]
    proof fn close_preserves_wf_streams(o: Connection, n: Connection)
        requires
            o.wf_streams(),
            n.streams is None,
            n.dead == o.dead || (o.streams is Some && (n.dead matches Some(d) && d.wf())),
            !(n.lc.phase_spec() is Open),
        ensures
            n.wf_streams(),
    {
        reveal(parts::wf_streams);
    }

    /// `stream_write`, `stream_reset`, `stream_stop_sending`: only `streams` moved, and it stays well formed.
    #[verifier::spinoff_prover]
    proof fn stream_op_preserves_wf_parts(o: Connection, n: Connection)
        requires
            o.wf_parts(),
            n == (Connection { streams: n.streams, ..o }),
            o.streams is Some ==> n.streams is Some,
        ensures
            n.wf_parts(),
    {
        reveal(parts::wf_parts);
    }

    #[verifier::spinoff_prover]
    proof fn stream_op_preserves_wf_streams(o: Connection, n: Connection)
        requires
            o.wf_streams(),
            n == (Connection { streams: n.streams, ..o }),
            o.streams is None ==> n.streams is None,
            n.streams matches Some(s) ==> s.wf() && !s.failed_spec(),
        ensures
            n.wf_streams(),
    {
        reveal(parts::wf_streams);
    }

    /// A path edited (`take_path_frames`): `paths` still well formed and holding the handshake path.
    #[verifier::spinoff_prover]
    proof fn paths_edit_preserves_wf_parts(o: Connection, n: Connection)
        requires
            o.wf_parts(),
            n == (Connection { paths: n.paths, ..o }),
            n.paths.wf(),
            n.paths.has(n.hs_path),
        ensures
            n.wf_parts(),
    {
        reveal(parts::wf_parts);
    }

    /// `accept`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn accept_ensures(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
        r: Option<Connection>,
    ) -> bool {
        &&& r is None <==> (!(first.kind is Initial) || datagram_len < MIN_INITIAL_DATAGRAM
            || first.dcid@.len() < 8 || first.dcid@.len() > MAX_CID_LEN || first.scid@.len()
            > MAX_CID_LEN || !local_tp_ok(local_tp@))
        &&& r matches Some(c) ==> c.wf() && c.out_log() == Seq::<SpecOutDatagram>::empty()
        &&& r matches Some(c) ==> c.settled()
        &&& r matches Some(c) ==> c.odcid_spec() == first.dcid@
        //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
        //# a mismatch between values received from a peer in these transport
        //# parameters and the value sent in the corresponding Destination or
        //# Source Connection ID fields of Initial packets.
        // The value `on_peer_params` checks initial_source_connection_id against: the Source
        // Connection ID field of the client's first Initial.
        &&& r matches Some(c) ==> c.client_scid_spec() == first.scid@
        // No transport parameters yet: TLS delivers them later (`on_peer_params`).
        &&& r matches Some(c) ==> !c.peer_tp_known_spec()
        &&& r matches Some(c) ==> c.crypto_base_spec(PacketKind::Initial) == 0 && c.crypto_base_spec(PacketKind::Handshake) == 0
        &&& r matches Some(c) ==> c.crypto_backlog() == 0
    }

    /// `on_datagram`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_datagram_ensures(
        old: Connection,
        new: Connection,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        r: Ghost<nat>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The pipeline half (9b2 Task 10d): `c_unit()` per unit of the packets' load (`plains_load`, at most the
        // datagram's bytes): the CRYPTO stores' walks and inserts, the stream-layer frames' work, an ACK's stream
        // removals, the first Handshake packet's discard. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md
        // owned by 9b4: the received packet numbers' ranges (Q15), the ACK's walk of the in-flight records (Q16) and,
        // per acknowledged frame, its SendStream or CRYPTO context's set update (`on_data_acked`, `on_reset_acked`,
        // O(log n) each, as many as the records acknowledged; carryover cat-C15-9b4), the CID, path and stream-entry
        // tables (Q13, Q14, Q17-Q20), the frame path's event pushes (Q21), a close (`close_internal`,
        // `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets' and frames' buffers it
        // frees are charged here (`c_pdrop`, `c_dgfix`, fix round 2); their builders are the opening's (Q22-Q25).
        &&& r@ <= c_dgram(plains_load(crate::protect::plains_view(packets@)))
        // Nothing handed over: nothing freed, nothing done.
        &&& packets@.len() == 0 && error is None ==> r@ == 0
        // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
        &&& new.crypto_kept_g(old, plains_crypto(crate::protect::plains_view(packets@)))
        &&& !(old.phase_spec() is Open) ==> new.crypto_kept(old)
        // §8.1: a datagram on a known path is counted, and nothing after undoes the count.
        &&& old.has_path(path) && !(old.phase_spec() is Draining) && !(old.phase_spec() is Closed) ==> recv_counted(
            old.amp_trace(path),
            new.amp_trace(path),
            datagram_len as nat,
        )
        // An error alone: it closes the connection iff its header passes the gate.
        &&& (packets@.len() == 0 && old.phase_spec() is Open ==> (error matches Some((_, h)) && old.gate_spec(path, datagram_len, &h) && old.has_path(path) ==> new.phase_spec() is Closing))
        &&& packets@.len() == 0 && old.phase_spec() is Open ==> (!(error matches Some((_, h))
            && old.gate_spec(path, datagram_len, &h)) ==> new.phase_spec() is Open)
    }

    /// `poll_transmit`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_transmit_ensures(old: Connection, new: Connection, now: u64, r: Option<OutDatagram>) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == match r {
            Some(d) => old.out_log().push(d@),
            None => old.out_log(),
        }
        &&& r matches Some(d) ==> transmit_ok(old, new, d@)
        &&& new.polled().len() > 0 ==> r is Some
        &&& r matches Some(d) ==> polled_placed(new.polled(), d@)
        &&& new.sent(PacketKind::Initial).inflight_spec().len() + new.sent(
            PacketKind::Handshake,
        ).inflight_spec().len() + new.sent(PacketKind::OneRtt).inflight_spec().len()
            <= MAX_INFLIGHT
        // P2.
        &&& r matches Some(d) ==> initial_padded(d@)
        // P3.
        &&& old.phase_spec() is Draining || old.phase_spec() is Closed ==> r is None
        &&& r matches Some(d) ==> (old.phase_spec() is Closing ==> only_close(d@) && new.close_sent(
            old,
            out_datagram_len(d@),
        ))
        // P6.
        &&& r matches Some(d) ==> same_dcid(d@)
        // P17.
        &&& r matches Some(d) ==> (old.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@))
        // P12.
        &&& r matches Some(d) ==> new.responses_echoed(old, d@)
        // §8.2.1: challenge data is what was drawn for the path.
        &&& r matches Some(d) ==> old.challenges_recorded(d@)
        // P13.
        &&& r matches Some(d) ==> path_expanded(d@, old.budget_at(d@.path))
        // P14.
        &&& r matches Some(d) ==> new.dcid_unshared(d@)
        // §12.3.
        &&& old.phase_spec() is Open ==> forall|k: PacketKind|
            #[trigger] old.live(k) && old.sent(k).next_pn_spec() == PN_MAX ==> r is None
                && new.phase_spec() is Closed
        // A send moves no timer to `now` or before.
        &&& now < u64::MAX && old.timers_later(now) ==> new.timers_later(now)
        // §13.2.1: nothing more to send, so no ACK that could go is due.
        &&& r is None ==> new.acks_later(now)
        // The nonce's domain (3e `protect_ok`): every packet number is below 2^62 - 1.
        &&& r matches Some(d) ==> forall|i: int|
            0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < PN_MAX
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
    }

    /// `on_timeout`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_timeout_ensures(old: Connection, new: Connection, now: u64, rand: &[u8; RAND_LEN]) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.timed_out(old, now)
        &&& new.timers_later(now)
        &&& now <= new.now_spec()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
    }

    /// `close`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn close_ensures(
        old: Connection,
        new: Connection,
        code: u64,
        app: bool,
        reason: &[u8],
        now: u64,
    ) -> bool {
        &&& new.paths_kept(old)
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& old.phase_spec() is Open ==> new.phase_spec() is Closing
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
        &&& old.phase_spec() is Open ==> new.close_spec() == Some((app, code, reason_cap(reason@)))
        &&& !(old.phase_spec() is Open) ==> new.close_spec() == old.close_spec()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
        &&& new.crypto_same(old)
    }

    /// `discard_closed`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn discard_closed_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.live(PacketKind::OneRtt) == old.live(PacketKind::OneRtt)
        &&& !(old.phase_spec() is Closed) ==> new == old
        &&& old.phase_spec() is Closed ==> !new.live(PacketKind::Initial) && !new.live(
            PacketKind::Handshake,
        )
        &&& old.phase_spec() is Closed && (forall|k: PacketKind| #[trigger] old.crypto_held(k) == 0)
            ==> new.closed_retired()
        &&& r@ <= 2 * (crate::avl::c_join2() * 127 + 1 + c_sfree())
    }

    /// `backlog_step`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn backlog_step_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.stream_backlog() ==> new.rx_measure() < old.rx_measure()
        // The send side's teardown (D10 (e)): a CRYPTO send context's slot or a closed connection's streams.
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        &&& r@ <= B_PUMP + c_dsome()
    }

    /// `free_teardown`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn free_teardown_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& r@ <= B_PUMP
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
    }

    /// `crypto_read`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn crypto_read_ensures(
        old: Connection,
        new: Connection,
        level: PacketKind,
        max: u64,
        old_out: CapVec<u8>,
        new_out: CapVec<u8>,
        r: Ghost<nat>,
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new.out_log() == old.out_log()
        &&& new_out@.len() <= old.crypto_end_spec(level) - old.crypto_base_spec(level)
        &&& old.phase_spec() is Open ==> new_out@.len() == crypto_read_len(old, level, max)
        &&& old.phase_spec() is Open ==> new.crypto_base_spec(level) == old.crypto_base_spec(level)
            + new_out@.len()
        // A read of at least the unread bytes drains the level.
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> new.crypto_base_spec(level) == old.crypto_contiguous_spec(level)
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> crypto_drained(new, level)
        &&& old.crypto_end_spec(level) <= old.crypto_base_spec(level) ==> new_out@.len() == 0
        // The read hands over exactly the bytes its offset passes; no other level's moves.
        &&& new.crypto_kept_but(old, Some(level))
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        &&& !(old.phase_spec() is Open) ==> new_out@.len() == 0
        &&& new.phase_spec() == old.phase_spec()
        &&& drained_kept(new, old)
        &&& new.crypto_held(level) + new_out@.len() == old.crypto_held(level)
        &&& new.crypto_backlog() + new_out@.len() == old.crypto_backlog()
        // The cost: linear in the bytes it may take (`CryptoStream::read`).
        &&& r@ <= 18 * crypto_read_len(old, level, max) + 5608
    }

    /// `crypto_write`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn crypto_write_ensures(old: Connection, new: Connection, level: PacketKind, data: &[u8]) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.crypto_kept(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& new.phase_spec() == old.phase_spec()
        &&& drained_kept(new, old)
        &&& new.crypto_flushed(level)
    }

    /// `on_peer_params`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_peer_params_ensures(old: Connection, new: Connection, tp: &TransportParams, now: u64) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& old.phase_spec() is Open && !(new.phase_spec() is Open) ==> {
            &&& new.phase_spec() is Closing
            &&& new.close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()))
            &&& tp@.initial_source_connection_id != Some(old.client_scid_spec())
        }
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() ==> (!(new.phase_spec() is Open)
            <==> tp@.initial_source_connection_id != Some(old.client_scid_spec()))
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() && tp@.initial_source_connection_id is None
            ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()))
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
            && new.close_spec() == old.close_spec()
        &&& new.crypto_kept_base(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& drained_kept(new, old)
    }

    /// `on_handshake_complete`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_handshake_complete_ensures(
        old: Connection,
        new: Connection,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        r: Ghost<nat>,
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
        &&& old.phase_spec() is Open && !old.live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
            ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty()))
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.crypto_kept(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& new.phase_spec() is Open ==> old.phase_spec() is Open
        &&& drained_kept(new, old)
        &&& new.phase_spec() is Open ==> new.live(PacketKind::OneRtt)
        &&& new.live(PacketKind::OneRtt) ==> crypto_drained(new, PacketKind::Initial)
            && crypto_drained(new, PacketKind::Handshake)
        // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
        // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
        &&& r@ <= (if !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) {
            2 * (crate::avl::c_join2() * 127 + 1 + c_sfree())
        } else {
            0
        })
    }

    /// `on_tls_alert`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_tls_alert_ensures(old: Connection, new: Connection, alert: u8, now: u64) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& old.phase_spec() is Open ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, (CRYPTO_ERROR_BASE + alert as u64) as u64, Seq::<u8>::empty()))
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
            && new.close_spec() == old.close_spec()
        &&& new.crypto_kept(old)
    }

    /// `stream_write`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_write_ensures(
        old: Connection,
        new: Connection,
        id: u64,
        data: &[u8],
        fin: bool,
        r: Result<usize, ()>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old.send_room_spec(id))
        &&& r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> new.fin_written(id) == (fin && n
            == data@.len())
        &&& (r matches Ok(n) && n == data@.len() ==> new.flushed(id))
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `stream_reset`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_reset_ensures(old: Connection, new: Connection, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `stream_stop_sending`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_stop_sending_ensures(old: Connection, new: Connection, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `on_reset_candidate`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_reset_candidate_ensures(old: Connection, new: Connection, tail: &[u8; 16], now: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& old.reset_matches(tail@) && old.phase_spec() is Open ==> new.phase_spec() is Draining
        &&& old.reset_matches(tail@) ==> !(new.phase_spec() is Open)
        &&& !old.reset_matches(tail@) ==> new.phase_spec() == old.phase_spec()
        &&& forall|q: PathId| #[trigger] new.amp_trace(q) == old.amp_trace(q)
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
    }

    /// `poll_stream_events`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_stream_events_ensures(
        old: Connection,
        new: Connection,
        old_out: Vec<StreamEvent>,
        new_out: Vec<StreamEvent>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new_out@ == old_out@ + old.events_spec()
        &&& new.events_spec().len() == 0
        &&& new.keeps_later(old)
    }

    /// `poll_cid_updates`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_cid_updates_ensures(
        old: Connection,
        new: Connection,
        old_out: Vec<CidUpdate>,
        new_out: Vec<CidUpdate>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.updates_spec().len() == 0
        &&& new.tokens_in_sync()
        &&& new_out@.len() >= old_out@.len() + old.updates_spec().len()
        &&& forall|i: int|
            0 <= i < old.updates_spec().len() ==> #[trigger] new_out@[old_out@.len()
                + i] == old.updates_spec()[i]
        &&& removes_before_adds(new_out@.skip(old_out@.len() as int))
        &&& tokens_changed(
            new_out@.skip(old_out@.len() as int),
            old.registered(),
            new.registered(),
        )
        &&& tokens_covered(
            new_out@.skip(old_out@.len() as int),
            old.registered(),
            new.registered(),
        )
        &&& new.keeps_later(old)
    }

    /// §9.5: no path holds an unused peer CID, so `use_next()` never reuses a path's CID.
    proof fn lemma_unused_cid_unheld(&self, i: int, q: PathId)
        requires
            self.wf(),
            0 <= i < self.peer_cids.entries().len(),
            !self.peer_cids.entries()[i].3,
            self.paths.has(q),
        ensures
            self.paths.path(q).dcid != Some(self.peer_cids.entries()[i].1@),
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        let e = self.peer_cids.entries();
        self.peer_cids.lemma_wf();
        if self.paths.path(q).dcid == Some(e[i].1@) {
            let j = choose|j: int| 0 <= j < e.len() && (#[trigger] e[j]).1@ == e[i].1@ && e[j].3;
            if j < i {
                assert(e[j].1@ != e[i].1@);
            } else {
                assert(e[i].1@ != e[j].1@);
            }
        }
    }

    // =========================================================================
    // Accept
    // =========================================================================

    /// A connection for this client's first Initial. Nothing is processed or counted: the
    /// shell next calls `on_datagram` with the whole datagram.
    pub fn accept(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
    ) -> (r: Option<Connection>)
        requires
            plain_wf(first@),
        ensures
            Self::accept_ensures(first, datagram_len, path, now, rand, local_tp, r),
    {
        Self::accept_body(first, datagram_len, path, now, rand, local_tp)
    }

    #[verifier::spinoff_prover]
    fn accept_body(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
    ) -> (r: Option<Connection>)
        requires
            plain_wf(first@),
        ensures
            r is None <==> (!(first.kind is Initial) || datagram_len < MIN_INITIAL_DATAGRAM
                || first.dcid@.len() < 8 || first.dcid@.len() > MAX_CID_LEN || first.scid@.len()
                > MAX_CID_LEN || !local_tp_ok(local_tp@)),
            r matches Some(c) ==> c.wf() && c.out_log() == Seq::<SpecOutDatagram>::empty(),
            r matches Some(c) ==> c.settled(),
            r matches Some(c) ==> c.odcid_spec() == first.dcid@,
            //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
            //# a mismatch between values received from a peer in these transport
            //# parameters and the value sent in the corresponding Destination or
            //# Source Connection ID fields of Initial packets.
            // The value `on_peer_params` checks initial_source_connection_id against: the Source
            // Connection ID field of the client's first Initial.
            r matches Some(c) ==> c.client_scid_spec() == first.scid@,
            // No transport parameters yet: TLS delivers them later (`on_peer_params`).
            r matches Some(c) ==> !c.peer_tp_known_spec(),
            r matches Some(c) ==> c.crypto_base_spec(PacketKind::Initial) == 0 && c.crypto_base_spec(PacketKind::Handshake) == 0,
            r matches Some(c) ==> c.crypto_backlog() == 0,
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_amp); reveal(parts::wf_pn); reveal(parts::wf_log_paths); reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        if datagram_len < MIN_INITIAL_DATAGRAM || !is_local_tp_ok(local_tp) {
            return None;
        }
        let mut l0 = [0u8; 8];
        l0.copy_from_slice(slice_subrange(rand.as_slice(), 0, 8));
        let mut token0 = [0u8; 16];
        token0.copy_from_slice(slice_subrange(rand.as_slice(), 8, 24));
        let ids = match from_first(first.kind, first.dcid.as_slice(), first.scid.as_slice(), l0) {
            Some(h) => h,
            None => return None,
        };
        // Never true (§8.1.3): the client stays unvalidated.
        let _ = token_validates(first.token.as_slice());
        let filled = ids.fill_local_tp(local_tp, token0);
        let mut paths = Paths::new(path);
        proof {
            assert(paths.ids()[0] == path);
        }
        paths.set_dcid(path, Some(first.scid.as_slice()));
        let mut cid_updates = Vec::new();
        cid_updates.push(CidUpdate::Add(slice_to_vec(ids.odcid())));
        cid_updates.push(CidUpdate::Add(slice_to_vec(l0.as_slice())));
        let peer_cids = PeerCids::new(first.scid.as_slice());
        let c = Connection {
            now,
            hs_path: path,
            ids,
            local_tp: filled,
            peer_tp: None,
            paths,
            lc: Lifecycle::new(),
            idle: IdleTimer::new(now),
            recovery: Recovery::new(),
            recv_i: RecvPns::new(PacketKind::Initial),
            recv_h: RecvPns::new(PacketKind::Handshake),
            recv_1: RecvPns::new(PacketKind::OneRtt),
            sent_i: SentPackets::new(),
            sent_h: SentPackets::new(),
            sent_1: SentPackets::new(),
            live_i: true,
            live_h: true,
            complete: false,
            crx_i: CryptoStream::new(),
            crx_h: CryptoStream::new(),
            crx_1: CryptoStream::new(),
            ctx_i: SendStream::new(VARINT_MAX),
            ctx_h: SendStream::new(VARINT_MAX),
            streams: None,
            dead: None,
            events: Vec::new(),
            local_cids: LocalCids::new(l0, token0),
            peer_cids,
            cid_updates,
            tokens_registered: Vec::new(),
            hs_done: HsDone::No,
            probe_i: false,
            probe_h: false,
            probe_1: false,
            spin: false,
            chal_used: 0,
            out_log: Ghost(Seq::empty()),
            polled: Ghost(Seq::empty()),
            pend: Ghost(pend_empty()),
        };
        proof {
            lemma_pieces_init();
            let ghost e = c.peer_cids.entries();
            assert(e[0].1@ == first.scid@);
            let ghost ids_seq = c.paths.ids();
            assert(ids_seq.len() == 1);
            c.paths.lemma_wf();
            assert forall|q: PathId| #[trigger] c.paths.has(q) implies q == path by {
                let i = choose|i: int| 0 <= i < ids_seq.len() && ids_seq[i] == q;
                assert(i == 0);
            }
            assert(c.paths.has(path)) by {
                assert(ids_seq[0] == path);
            }
            assert(c.wf_parts()) by {
                reveal(crate::crx::crx_ok);
                assert(c.cid_updates@.len() == 2);
                lemma_ctx_both(c);
            }
            lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
            assert(c.wf_amp());
            assert(c.wf_dcids());
            assert(c.sent_i.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.sent_h.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.sent_1.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.wf_pieces());
        }
        Some(c)
    }

}

} // verus!

