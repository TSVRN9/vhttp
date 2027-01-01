//! Transmit: the datagram's records (RFC 9002 A.5 `OnPacketSent`), made in one pass once every packet is final, padding
//! included (ruling COORD-CT121; quiche and ngtcp2 record a packet once it is final too). `unrec` is
//! what a datagram being built still owes the recovery, `flight_counted` what the pass leaves.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{m_record, sized};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecPathCc, SpecRecovery};
#[cfg(verus_keep_ghost)]
use super::sizes::{built_sizes, log_below, rec_of, sizes_k, Ents};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{clamped, numbered, sents};
#[cfg(verus_keep_ghost)]
pub(crate) use crate::api_spec::ld_sent::{elic, in_flight};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_sent::{flying, idle_sent, lemma_more_none, lemma_more_step, on_path, sent_more};
#[cfg(verus_keep_ghost)]
use crate::sent_store::rec_view;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{cc_room_spec, cwnd_gate, gate_room, lost_pending, rec_step_sent, send_room_spec, sp, MAX_RECORDS};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// An ACK and nothing else, no padding: not in flight, so it needs no record.
pub(super) open spec fn lone_ack(p: SpecOutPacket) -> bool {
    &&& p.frames.len() == 1
    &&& p.frames[0] is Ack
    &&& p.padding == 0
}

/// One of the first `n` packets of `s` is an ack-eliciting one of space `k`: what an owed probe of `k` is spent on.
pub(super) open spec fn probe_in(s: Seq<SpecOutPacket>, n: int, k: PacketKind) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] s[j]).kind == k && elic(s[j])
}

/// From `v0` to `v1`, an owed probe was spent only on an ack-eliciting packet of its space, in `s` (RFC 9002 §6.2.4).
pub(super) open spec fn probes_elicit(v0: SpecRecovery, v1: SpecRecovery, s: Seq<SpecOutPacket>) -> bool {
    forall|k: PacketKind| v0.probes_owed[sp(k)] > 0 && v1.probes_owed[sp(k)] == 0 ==> #[trigger] probe_in(s, s.len() as int, k)
}

/// The packets of `s` to record.
pub(super) open spec fn n_elic(s: Seq<SpecOutPacket>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        n_elic(s.drop_last()) + if elic(s.last()) { 1nat } else { 0 }
    }
}

/// The bytes of `s` in flight.
pub(super) open spec fn flight_len(s: Seq<SpecOutPacket>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        flight_len(s.drop_last()) + if in_flight(s.last()) { out_packet_len(s.last()) } else { 0 }
    }
}

/// Every packet of `s` is of a space before `x` (`sp`).
pub(super) open spec fn kinds_to(s: Seq<SpecOutPacket>, x: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> sp((#[trigger] s[i]).kind) < x
}

/// `e` holds packet `p`'s record, with its length.
pub(super) open spec fn holds_rec(e: Ents, p: SpecOutPacket) -> bool {
    exists|m: int| 0 <= m < e.len() && (#[trigger] e[m]).0 == p.pn && rec_of(e[m].1, p)
}

/// The first `n` packets of `s` in flight each have their record.
#[verifier::opaque]
pub(super) open spec fn recorded(r: RecSpaces, s: Seq<SpecOutPacket>, n: int) -> bool {
    forall|j: int| 0 <= j < n && in_flight(#[trigger] s[j]) ==> holds_rec(r.store(s[j].kind).ents(), s[j])
}

/// Store `k` gained packet `p`'s record, with its length; the other stores are as they were.
pub(super) open spec fn rec_pushed(r0: RecSpaces, r1: RecSpaces, k: PacketKind, p: SpecOutPacket) -> bool {
    &&& crate::api_spec::ld_run::ld_dry(r0.ld(), r1.ld())
    &&& r1.others_same(r0, k)
    &&& r1.store(k).ents() == r0.store(k).ents().push(r1.store(k).ents().last())
    &&& r1.store(k).ents().last().0 == p.pn
    &&& rec_of(r1.store(k).ents().last().1, p)
    &&& r1.store(k).ents().last().1.frames@ == crate::rec_frames::descs(p.frames)
    &&& forall|j: PacketKind| sp(j) != sp(k) ==> #[trigger] numbered(r1.ld().steps, j) == numbered(r0.ld().steps, j)
    &&& r1.store(k).ents().last().1.pn == p.pn
    &&& sents(r1.ld().steps) == sents(r0.ld().steps).push((k, rec_view(r1.store(k).ents().last().1)))
}

/// Store `k` gave out a packet number and nothing else moved.
pub(super) open spec fn rs_pn(r0: RecSpaces, r1: RecSpaces, k: PacketKind) -> bool {
    &&& crate::api_spec::ld_run::ld_dry(r0.ld(), r1.ld())
    &&& r1.others_same(r0, k)
    &&& r1.store(k).ents() == r0.store(k).ents()
    &&& r1.view() == r0.view()
    &&& forall|j: PacketKind| #[trigger] numbered(r1.ld().steps, j) == (numbered(r0.ld().steps, j) || sp(j) == sp(k))
    &&& sents(r1.ld().steps) == sents(r0.ld().steps)
    &&& r1.clock() == r0.clock()
    &&& forall|m: int| 0 <= m < r1.store(k).ents().len() ==> (#[trigger] r1.store(k).ents()[m]).0 + 1
        < r1.store(k).next_pn_spec()
}

/// A lone ACK is out of flight and holds no piece.
pub(super) proof fn lemma_lone_ack(p: SpecOutPacket)
    requires
        lone_ack(p),
    ensures
        !elic(p),
        !in_flight(p),
        frame_pieces(p.frames) == Multiset::<PieceKey>::empty(),
{
    lemma_frame_pieces_none(p.frames);
}

/// An ACK frame takes at least 3 bytes, so with a packet number it spans the sample unpadded.
pub(super) proof fn lemma_ack_spans(f: SpecFrame)
    requires
        f is Ack,
        frame_wf(f),
    ensures
        spec_frames_bytes(seq![f]).len() >= 3,
{
    let a = f->Ack_0;
    reveal_with_fuel(spec_frames_bytes, 2);
    assert(seq![f].skip(1) =~= Seq::<SpecFrame>::empty());
    theorem_serialize_matches_rfc(spec_frame_type(f));
    theorem_serialize_matches_rfc(a.largest);
    theorem_serialize_matches_rfc(a.delay);
}

proof fn lemma_probe_in(s: Seq<SpecOutPacket>, n: int, k: PacketKind)
    ensures
        probe_in(s, n, k) ==> probe_in(s, n + 1, k),
{
    if probe_in(s, n, k) {
        let j = choose|j: int| 0 <= j < n && (#[trigger] s[j]).kind == k && elic(s[j]);
        assert(s[j].kind == k);
    }
}

pub(super) proof fn lemma_n_elic_step(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        n_elic(s.take(i + 1)) == n_elic(s.take(i)) + if elic(s[i]) { 1nat } else { 0 },
        flight_len(s.take(i + 1)) == flight_len(s.take(i)) + if in_flight(s[i]) { out_packet_len(s[i]) } else { 0 },
{
    let t = s.take(i + 1);
    assert(t.drop_last() =~= s.take(i));
    assert(t.last() == s[i]);
}

pub(super) proof fn lemma_n_elic_le(s: Seq<SpecOutPacket>)
    ensures
        n_elic(s) <= s.len(),
        flight_len(s) <= packets_len(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_n_elic_le(s.drop_last());
    }
}

pub(super) proof fn lemma_n_elic_push(s: Seq<SpecOutPacket>, p: SpecOutPacket)
    ensures
        n_elic(s.push(p)) == n_elic(s) + if elic(p) { 1nat } else { 0 },
{
    assert(s.push(p).drop_last() =~= s);
}

/// The bytes in flight before packet `i` and `i`'s own are at most the datagram's.
proof fn lemma_flight_room(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        flight_len(s.take(i)) + out_packet_len(s[i]) <= packets_len(s),
    decreases s.len(),
{
    let t = s.drop_last();
    if i == s.len() - 1 {
        assert(s.take(i) =~= t);
        lemma_n_elic_le(t);
    } else {
        assert(s.take(i) =~= t.take(i));
        assert(t[i] == s[i]);
        lemma_flight_room(t, i);
    }
}

/// The same frames elicit alike.
pub(super) proof fn lemma_n_elic_same(s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>)
    requires
        s.len() == t.len(),
        forall|j: int| 0 <= j < s.len() ==> #[trigger] elic(s[j]) == elic(t[j]),
    ensures
        n_elic(s) == n_elic(t),
    decreases s.len(),
{
    if s.len() > 0 {
        let (a, b) = (s.drop_last(), t.drop_last());
        assert forall|j: int| 0 <= j < a.len() implies #[trigger] elic(a[j]) == elic(b[j]) by {
            assert(a[j] == s[j] && b[j] == t[j]);
            assert(elic(s[j]) == elic(t[j]));
        }
        lemma_n_elic_same(a, b);
        assert(elic(s[s.len() - 1]) == elic(t[s.len() - 1]));
    }
}

/// Packet `i`'s record joined its store: every other packet of `s` is of another space.
pub(super) proof fn lemma_built_push_rec(r0: RecSpaces, r1: RecSpaces, s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
        built_sizes(r0, s),
        rec_pushed(r0, r1, s[i].kind, s[i]),
        forall|a: int, b: int| 0 <= a < b < s.len() ==> sp((#[trigger] s[a]).kind) < sp((#[trigger] s[b]).kind),
    ensures
        built_sizes(r1, s),
{
    reveal(built_sizes);
    let k = s[i].kind;
    let (e, f) = (r0.store(k).ents(), r1.store(k).ents());
    assert(sizes_k(s, k, f)) by {
        assert(sizes_k(s, k, e)) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        reveal(sizes_k);
        assert forall|j: int, m: int|
            #![trigger s[j], f[m]]
            0 <= j < s.len() && 0 <= m < f.len() && s[j].kind == k && s[j].pn == f[m].0 implies rec_of(f[m].1, s[j]) by {
            if m < e.len() {
                assert(f[m] == e[m]);
            } else {
                assert(j == i);
            }
        }
    }
    let (a, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    match k {
        PacketKind::Initial => { assert(r1.store(h) == r0.store(h) && r1.store(o) == r0.store(o)); },
        PacketKind::Handshake => { assert(r1.store(a) == r0.store(a) && r1.store(o) == r0.store(o)); },
        PacketKind::OneRtt => { assert(r1.store(a) == r0.store(a) && r1.store(h) == r0.store(h)); },
    }
}

/// The first `i` packets recorded, and now packet `i`: its record pushed, or it is out of flight and `rs` kept.
proof fn lemma_recorded_step(r0: RecSpaces, r1: RecSpaces, s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
        recorded(r0, s, i),
        rec_pushed(r0, r1, s[i].kind, s[i]) || (r1 == r0 && !in_flight(s[i])),
    ensures
        recorded(r1, s, i + 1),
{
    reveal(recorded);
    let k = s[i].kind;
    assert forall|j: int| 0 <= j < i + 1 && in_flight(#[trigger] s[j]) implies holds_rec(r1.store(s[j].kind).ents(), s[j]) by {
        if r1 != r0 {
            let (e, f) = (r0.store(k).ents(), r1.store(k).ents());
            if j == i {
                assert(f[f.len() - 1].0 == s[i].pn);
            } else if s[j].kind == k {
                let m = choose|m: int| 0 <= m < e.len() && (#[trigger] e[m]).0 == s[j].pn && rec_of(e[m].1, s[j]);
                assert(f[m] == e[m]);
            } else {
                assert(sp(s[j].kind) != sp(k)) by {
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                assert(r1.store(s[j].kind) == r0.store(s[j].kind));
            }
        }
    }
}

impl Connection {
    /// Packet `s[i]`, built and not recorded: it took its space's last number, its pieces are pending, and it is a lone
    /// ACK or has a record slot once the packets before it are recorded, with the window's room or an owed probe.
    pub(super) open(super) spec fn unrec_at(&self, s: Seq<SpecOutPacket>, i: int) -> bool {
        let (p, k) = (s[i], s[i].kind);
        let st = self.rs.store(k);
        &&& self.tx_live(k)
        &&& numbered(self.rs.ld().steps, k)
        &&& out_packet_sized(p)
        &&& p.frames.len() <= MAX_REC_FRAMES
        &&& p.pn + 1 == st.next_pn_spec()
        &&& forall|m: int| 0 <= m < st.ents().len() ==> (#[trigger] st.ents()[m]).0 < p.pn
        &&& log_below(self.out_log@, k, p.pn)
        &&& pend_of(self.pend@, k) == frame_pieces(p.frames)
        &&& !on_path(p)
        &&& if elic(p) { self.room_after_for(k, n_elic(s.take(i)), p.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(p) }
    }

    /// The datagram's packets `s`, at most one per space in order, are built and none is recorded.
    #[verifier::opaque]
    pub(super) open(super) spec fn unrec(&self, s: Seq<SpecOutPacket>) -> bool {
        &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] self.unrec_at(s, i)
        &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> sp((#[trigger] s[i]).kind) < sp((#[trigger] s[j]).kind)
        &&& forall|k: PacketKind| (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).kind != k) ==> #[trigger] pend_of(
            self.pend@,
            k,
        ) == Multiset::<PieceKey>::empty()
        &&& packets_len(s) <= MAX_DATAGRAM
    }

    /// RFC 9000 §19.6: a built Initial or Handshake packet's CRYPTO frames hold bytes its level's context counts as sent.
    pub(super) proof fn lemma_unrec_below(&self, s: Seq<SpecOutPacket>)
        requires
            self.wf(),
            self.unrec(s),
        ensures
            forall|i: int|
                0 <= i < s.len() && (#[trigger] s[i]).kind == PacketKind::Initial ==> crate::api_spec::crypto_log::frames_below(
                    s[i].frames,
                    self.ctx_i.sent_end_spec() as nat,
                ),
            forall|i: int|
                0 <= i < s.len() && (#[trigger] s[i]).kind == PacketKind::Handshake ==> crate::api_spec::crypto_log::frames_below(
                    s[i].frames,
                    self.ctx_h.sent_end_spec() as nat,
                ),
    {
        assert forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == PacketKind::Initial implies crate::api_spec::crypto_log::frames_below(
            s[i].frames,
            self.ctx_i.sent_end_spec() as nat,
        ) by {
            reveal(Connection::unrec);
            assert(self.unrec_at(s, i));
            self.lemma_pend_below(s[i].frames, PacketKind::Initial);
        }
        assert forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == PacketKind::Handshake implies crate::api_spec::crypto_log::frames_below(
            s[i].frames,
            self.ctx_h.sent_end_spec() as nat,
        ) by {
            reveal(Connection::unrec);
            assert(self.unrec_at(s, i));
            self.lemma_pend_below(s[i].frames, PacketKind::Handshake);
        }
    }

    /// Frames whose pieces are a handshake level's pending ones: each CRYPTO frame's piece is in flight on its context.
    proof fn lemma_pend_below(&self, fs: Seq<SpecFrame>, k: PacketKind)
        requires
            self.wf(),
            !(k is OneRtt),
            pend_of(self.pend@, k) == frame_pieces(fs),
        ensures
            crate::api_spec::crypto_log::frames_below(fs, if k is Initial { self.ctx_i.sent_end_spec() as nat } else { self.ctx_h.sent_end_spec() as nat }),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let c = if k is Initial { self.ctx_i } else { self.ctx_h };
        assert forall|j: int| 0 <= j < fs.len() implies (#[trigger] fs[j] matches SpecFrame::Crypto { offset, data } ==> (data.len() > 0
            ==> offset + data.len() <= c.sent_end_spec())) by {
          if fs[j] matches SpecFrame::Crypto { offset, data } && data.len() > 0 {
            let p = piece_of(fs[j])->0;
            assert(fs =~= fs.take(j).push(fs[j]) + fs.skip(j + 1));
            lemma_frame_pieces_add(fs.take(j).push(fs[j]), fs.skip(j + 1));
            lemma_frame_pieces_push(fs.take(j), fs[j]);
            assert(frame_pieces(fs).count(p) > 0);
            let all = padd(self.pend@, self.rs_pend());
            lemma_padd(self.pend@, self.rs_pend(), k, Multiset::empty());
            let m = pend_of(all, k);
            assert(m.count(p) > 0);
            reveal(parts::wf_pieces);
            reveal(pieces_ok);
            reveal(parts::wf_parts);
            assert(self.wf_parts());
            assert(self.wf_pieces());
            assert(crypto_exact(rec_pieces(Seq::<SentPacket>::empty()).add(m), c.flight_spec()));
            assert(rec_pieces(Seq::<SentPacket>::empty()).add(m).count((p.0, p.1)) > 0);
            c.lemma_flight_low(p.1);
          }
        }
    }

    pub(super) proof fn lemma_unrec_empty(&self)
        ensures
            self.pend@ == pend_empty() <==> self.unrec(Seq::<SpecOutPacket>::empty()),
    {
        reveal(Connection::unrec);
        assert(pend_of(self.pend@, PacketKind::Initial) == self.pend@.i);
        assert(pend_of(self.pend@, PacketKind::Handshake) == self.pend@.h);
        assert(pend_of(self.pend@, PacketKind::OneRtt) == self.pend@.o);
    }

    /// Space `k` has no packet in `s`: nothing of it is pending.
    pub(super) proof fn lemma_unrec_none(&self, s: Seq<SpecOutPacket>, k: PacketKind)
        requires
            self.unrec(s),
            kinds_to(s, sp(k)),
        ensures
            pend_of(self.pend@, k) == Multiset::<PieceKey>::empty(),
    {
        reveal(Connection::unrec);
    }

    /// No packet joined.
    pub(super) proof fn lemma_unrec_kept(&self, o: Connection, s: Seq<SpecOutPacket>)
        requires
            o.unrec(s),
            self.rs == o.rs,
            self.pend@ == o.pend@,
            self.out_log@ == o.out_log@,
            self.paths == o.paths,
            self.live_i == o.live_i && self.live_h == o.live_h && self.complete == o.complete && self.tx_open() == o.tx_open(),
        ensures
            self.unrec(s),
    {
        reveal(Connection::unrec);
        assert forall|i: int| 0 <= i < s.len() implies #[trigger] self.unrec_at(s, i) by {
            assert(o.unrec_at(s, i));
        }
    }

    /// `lemma_unrec_push`'s spaces without a packet: they hold no piece (split for the rlimit).
    proof fn lemma_unrec_push_pend(&self, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket, k: PacketKind)
        requires
            o.unrec(s),
            p.kind == k,
            pend_kept_but(o.pend@, self.pend@, k),
        ensures
            forall|j: PacketKind| (forall|i: int| 0 <= i < s.push(p).len() ==> (#[trigger] s.push(p)[i]).kind != j)
                ==> #[trigger] pend_of(self.pend@, j) == Multiset::<PieceKey>::empty(),
    {
        reveal(Connection::unrec);
        let t = s.push(p);
        assert forall|j: PacketKind| (forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind != j) implies #[trigger] pend_of(
            self.pend@,
            j,
        ) == Multiset::<PieceKey>::empty() by {
            assert(t[s.len() as int].kind != j);
            assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).kind != j by {
                assert(t[i] == s[i]);
            }
            assert(pend_of(self.pend@, j) == pend_of(o.pend@, j));
        }
    }

    /// `lemma_unrec_push`, packet by packet.
    #[verifier::spinoff_prover]
    proof fn lemma_unrec_push_at(&self, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket, k: PacketKind, i: int)
        requires
            o.unrec(s),
            kinds_to(s, sp(k)),
            p.kind == k,
            o.tx_live(k),
            self.live_i == o.live_i && self.live_h == o.live_h && self.complete == o.complete && self.tx_open() == o.tx_open(),
            rs_pn(o.rs, self.rs, k),
            p.pn + 1 == self.rs.store(k).next_pn_spec(),
            self.out_log@ == o.out_log@,
            self.paths == o.paths,
            log_below(o.out_log@, k, p.pn),
            pend_kept_but(o.pend@, self.pend@, k),
            pend_of(self.pend@, k) == frame_pieces(p.frames),
            out_packet_sized(p),
            p.frames.len() <= MAX_REC_FRAMES,
            !on_path(p),
            if elic(p) { o.room_after_for(k, n_elic(s), p.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(p) },
            packets_len(s.push(p)) <= MAX_DATAGRAM,
            0 <= i <= s.len(),
        ensures
            self.unrec_at(s.push(p), i),
    {
        hide(out_packet_sized);
        reveal(Connection::unrec);
        let t = s.push(p);
        if i < s.len() {
            assert(t[i] == s[i]);
            assert(o.unrec_at(s, i));
            assert(t.take(i) =~= s.take(i));
            let j = s[i].kind;
            assert(sp(j) < sp(k));
            assert(self.rs.store(j) == o.rs.store(j));
            assert(pend_of(self.pend@, j) == pend_of(o.pend@, j));
        } else {
            assert(t.take(i) =~= s);
        }
    }

    /// Packet `p` of space `k` joined, numbered by `rs_pn`.
    pub(super) proof fn lemma_unrec_push(&self, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket, k: PacketKind)
        requires
            o.unrec(s),
            kinds_to(s, sp(k)),
            p.kind == k,
            o.tx_live(k),
            self.live_i == o.live_i && self.live_h == o.live_h && self.complete == o.complete && self.tx_open() == o.tx_open(),
            rs_pn(o.rs, self.rs, k),
            p.pn + 1 == self.rs.store(k).next_pn_spec(),
            self.out_log@ == o.out_log@,
            self.paths == o.paths,
            log_below(o.out_log@, k, p.pn),
            pend_kept_but(o.pend@, self.pend@, k),
            pend_of(self.pend@, k) == frame_pieces(p.frames),
            out_packet_sized(p),
            p.frames.len() <= MAX_REC_FRAMES,
            !on_path(p),
            if elic(p) { o.room_after_for(k, n_elic(s), p.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(p) },
            packets_len(s.push(p)) <= MAX_DATAGRAM,
        ensures
            self.unrec(s.push(p)),
            kinds_to(s.push(p), sp(k) + 1),
    {
        hide(out_packet_sized);
        reveal(Connection::unrec);
        let t = s.push(p);
        assert(packets_len(s) <= packets_len(t)) by {
            assert(t.drop_last() =~= s);
        }
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] self.unrec_at(t, i) by {
            self.lemma_unrec_push_at(o, s, p, k, i);
        }
        self.lemma_unrec_push_pend(o, s, p, k);
    }

    /// `add_built_b`'s packet `v` joined `s`: `lemma_unrec_push` with its number above every logged one.
    pub(super) proof fn lemma_built_unrec_push(&self, c: Connection, s: Seq<SpecOutPacket>, v: SpecOutPacket, k: PacketKind)
        requires
            c.wf(),
            c.unrec(s),
            kinds_to(s, sp(k)),
            v.kind == k,
            c.tx_live(k),
            self.live_i == c.live_i && self.live_h == c.live_h && self.complete == c.complete && self.tx_open() == c.tx_open(),
            v.pn == c.sent(k).next_pn_spec(),
            self.sent(k).next_pn_spec() == v.pn + 1,
            rs_pn(c.rs, self.rs, k),
            self.out_log() == c.out_log(),
            self.paths == c.paths,
            pend_kept_but(c.pend@, self.pend@, k),
            pend_of(self.pend@, k) == frame_pieces(v.frames),
            out_packet_sized(v),
            v.frames.len() <= MAX_REC_FRAMES,
            no_path_frames(v.frames),
            if elic(v) { c.room_after_for(k, n_elic(s), v.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(v) },
            packets_len(s.push(v)) <= MAX_DATAGRAM,
        ensures
            self.unrec(s.push(v)),
            kinds_to(s.push(v), sp(k) + 1),
    {
        Connection::lemma_log_below(c, k);
        assert(self.rs.store(k).next_pn_spec() == v.pn + 1) by {
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        self.lemma_unrec_push(c, s, v, k);
    }

    /// Recording a built datagram's packets keeps `built_ok`.
    pub(super) proof fn lemma_built_recorded(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>, now: u64)
        requires
            c.built_ok(o, s),
            Connection::pass_kept(c, *self, now),
        ensures
            self.built_ok(o, s),
    {
        assert(self.tx_open() == c.tx_open() && self.spin == c.spin && self.now == c.now && self.local_tp == c.local_tp) by {
            reveal(Connection::tx_frame);
        }
        Connection::lemma_tx_levels(c, *self);
        Connection::lemma_pns_sent(*self, c);
        Connection::lemma_stx_writes(c, *self);
        assert forall|j: PacketKind| #[trigger] self.recv(j).heard() == o.recv(j).heard() by {
            assert(c.recv(j).heard() == o.recv(j).heard());
            match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s) by {
            assert(acks_told(o.recv(k), c.recv(k), k, s));
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        assert forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec() by {
            assert(self.sent(j) == c.sent(j));
        }
        assert forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec() by {
            assert(self.sent(j) == c.sent(j));
        }
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(self.sent(k) == c.sent(k));
        }
    }

    /// Packet 0, the ack-eliciting Initial, padded by `x` before its record.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_unrec_padded(&self, s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>, x: nat)
        requires
            self.unrec(s),
            s.len() > 0,
            t == s.update(0, padded(s[0], x)),
            has_eliciting_initial(s),
            out_packet_sized(t[0]),
            packets_len(t) <= MAX_DATAGRAM,
        ensures
            self.unrec(t),
    {
        hide(out_packet_sized);
        reveal(Connection::unrec);
        let (a, b) = choose|a: int, b: int|
            0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                spec_frame_type(#[trigger] s[a].frames[b]),
            );
        assert(a == 0) by {
            if a > 0 {
                assert(sp(s[0].kind) < sp(s[a].kind));
            }
        }
        assert(elic(s[0]));
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] t[i]).kind == s[i].kind && t[i].frames == s[i].frames
            && t[i].pn == s[i].pn && elic(t[i]) == elic(s[i]) by {}
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] self.unrec_at(t, i) by {
            assert(self.unrec_at(s, i));
            let (u, v) = (s.take(i), t.take(i));
            assert forall|j: int| 0 <= j < u.len() implies #[trigger] elic(u[j]) == elic(v[j]) by {
                assert(u[j] == s[j] && v[j] == t[j]);
            }
            lemma_n_elic_same(u, v);
        }
        assert forall|k: PacketKind| (forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind != k) implies #[trigger] pend_of(
            self.pend@,
            k,
        ) == Multiset::<PieceKey>::empty() by {
            assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).kind != k by {
                assert(t[i].kind != k);
            }
        }
    }

    /// No record of `rs` has the number of a packet of `s`.
    proof fn lemma_unrec_sizes(&self, s: Seq<SpecOutPacket>)
        requires
            self.unrec(s),
        ensures
            built_sizes(self.rs, s),
            recorded(self.rs, s, 0),
    {
        reveal(Connection::unrec);
        reveal(built_sizes);
        reveal(sizes_k);
        reveal(recorded);
        assert forall|k: PacketKind| sizes_k(s, k, #[trigger] self.rs.store(k).ents()) by {
            let e = self.rs.store(k).ents();
            assert forall|j: int, m: int|
                #![trigger s[j], e[m]]
                0 <= j < s.len() && 0 <= m < e.len() && s[j].kind == k && s[j].pn == e[m].0 implies rec_of(e[m].1, s[j]) by {
                assert(self.unrec_at(s, j));
            }
        }
        assert(sizes_k(s, PacketKind::Initial, self.rs.store(PacketKind::Initial).ents()));
        assert(sizes_k(s, PacketKind::Handshake, self.rs.store(PacketKind::Handshake).ents()));
        assert(sizes_k(s, PacketKind::OneRtt, self.rs.store(PacketKind::OneRtt).ents()));
    }

    /// The record pass from `o` on `s`, `i` packets in: the rest are as `o` had them, the bytes and records of the first
    /// `i` have joined.
    #[verifier::opaque]
    spec fn rec_mid(o: Connection, c: Connection, s: Seq<SpecOutPacket>, i: int, now: u64) -> bool {
        let (v0, v1) = (o.rs.view(), c.rs.view());
        let q = path_slot(o.paths.active_spec());
        &&& forall|j: int| i <= j < s.len() ==> {
            &&& c.rs.store((#[trigger] s[j]).kind) == o.rs.store(s[j].kind)
            &&& numbered(o.rs.ld().steps, s[j].kind) ==> numbered(c.rs.ld().steps, s[j].kind)
            &&& pend_of(c.pend@, s[j].kind) == pend_of(o.pend@, s[j].kind)
            &&& v1.probes_owed[sp(s[j].kind)] == v0.probes_owed[sp(s[j].kind)]
        }
        &&& forall|k: PacketKind| (forall|j: int| i <= j < s.len() ==> (#[trigger] s[j]).kind != k) ==> #[trigger] pend_of(
            c.pend@,
            k,
        ) == Multiset::<PieceKey>::empty()
        &&& v1.probes_owed.len() == 3
        &&& forall|k: PacketKind| #[trigger] v1.probes_owed[sp(k)] == v0.probes_owed[sp(k)] || probe_in(s, i, k)
        &&& !crate::api_spec::ld_run::probe_owed(v0) ==> !crate::api_spec::ld_run::probe_owed(v1)
        &&& v1.space_gen == v0.space_gen
        &&& v1.records_total == v0.records_total + n_elic(s.take(i))
        &&& cwnd_gate(v1, q) == cwnd_gate(v0, q)
        &&& v1.cc[q].bytes_in_flight == v0.cc[q].bytes_in_flight + flight_len(s.take(i))
        &&& v1.burst_sent <= v0.burst_sent + flight_len(s.take(i))
        &&& rec_left(v1) + n_elic(s.take(i)) <= rec_left(v0)
        &&& sent_more(sents(o.rs.ld().steps), sents(c.rs.ld().steps), s.take(i), q, clamped(now, o.rs.clock()))
        &&& clamped(now, c.rs.clock()) == clamped(now, o.rs.clock())
    }

    proof fn lemma_mid_start(o: Connection, s: Seq<SpecOutPacket>, now: u64)
        requires
            o.unrec(s),
            o.rs.view().probes_owed.len() == 3,
        ensures
            Connection::rec_mid(o, o, s, 0, now),
    {
        reveal(Connection::unrec);
        lemma_more_none(sents(o.rs.ld().steps), path_slot(o.paths.active_spec()), clamped(now, o.rs.clock()));
        assert(s.take(0) =~= Seq::<SpecOutPacket>::empty());
        reveal(Connection::rec_mid);
        assert(s.take(0) =~= Seq::<SpecOutPacket>::empty());
    }

    /// Packet `i`'s turn: its slot is free, and the window's room, a whole datagram's before the first record, still
    /// holds it (RFC 9002 §7, §7.7), padding included.
    #[verifier::spinoff_prover]
    proof fn lemma_mid_ready(o: Connection, c: Connection, s: Seq<SpecOutPacket>, i: int, now: u64)
        requires
            0 <= i < s.len(),
            o.unrec(s),
            Connection::rec_mid(o, c, s, i, now),
            elic(s[i]),
            c.paths == o.paths,
            c.live_i == o.live_i && c.live_h == o.live_h && c.complete == o.complete && c.tx_open() == o.tx_open(),
            c.paths.has(c.paths.active_spec()),
            c.out_log@ == o.out_log@,
        ensures
            c.unrec_fits(s[i], c.paths.active_spec(), false),
    {
        hide(out_packet_sized);
        reveal(Connection::unrec);
        reveal(Connection::rec_mid);
        assert(o.unrec_at(s, i));
        lemma_flight_room(s, i);
        if s[i].kind is OneRtt && !o.complete {
            let (v0, v1, q) = (o.rs.view(), c.rs.view(), path_slot(o.paths.active_spec()));
            assert(send_room_spec(v0, q) >= 2 * MAX_DATAGRAM);
            assert(v1.records_total == v0.records_total);
            assert(send_room_spec(v1, q) + flight_len(s.take(i)) >= send_room_spec(v0, q));
        }
    }

    /// What `commit_record_b` needs of packet `p`, to send on `q` (`pd`: as a path datagram, never a probe).
    pub(super) open(super) spec fn unrec_fits(&self, p: SpecOutPacket, q: PathId, pd: bool) -> bool {
        let (st, v) = (self.rs.store(p.kind), self.rs.view());
        &&& self.paths.has(q)
        &&& self.tx_live(p.kind)
        &&& numbered(self.rs.ld().steps, p.kind)
        &&& elic(p)
        &&& out_packet_sized(p)
        &&& out_packet_len(p) <= MAX_DATAGRAM
        &&& p.frames.len() <= MAX_REC_FRAMES
        &&& p.pn + 1 == st.next_pn_spec()
        &&& forall|m: int| 0 <= m < st.ents().len() ==> (#[trigger] st.ents()[m]).0 < p.pn
        &&& log_below(self.out_log@, p.kind, p.pn)
        &&& pend_of(self.pend@, p.kind) == frame_pieces(p.frames)
        // N8: a discarded space records nothing.
        &&& v.space_gen[sp(p.kind)] == 0
        &&& v.records_total < MAX_RECORDS
        &&& !pd && v.probes_owed[sp(p.kind)] > 0 || out_packet_len(p) <= gate_room(v, path_slot(q), pd || p.frames.contains(SpecFrame::HandshakeDone))
        // While a PTO owes a probe only its probes go out, and what validates a path.
        &&& pd || v.probes_owed[sp(p.kind)] > 0 || !crate::api_spec::ld_run::probe_owed(v)
        // Before the handshake completes a 1-RTT packet leaves the burst allowance room (`rec_room_ok`).
        &&& p.kind is OneRtt ==> self.complete || out_packet_len(p) + MAX_DATAGRAM <= send_room_spec(v, path_slot(q))
    }

    /// ... what it adds to the counts (split from `lemma_mid_step` for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_mid_sums(o: Connection, c: Connection, n: Connection, s: Seq<SpecOutPacket>, i: int, now: u64)
        requires
            0 <= i < s.len(),
            o.unrec(s),
            Connection::rec_mid(o, c, s, i, now),
            elic(s[i]),
            n.pend@ == pend_with(c.pend@, s[i].kind, Multiset::empty()),
            rec_pushed(c.rs, n.rs, s[i].kind, s[i]),
            n.rs.store(s[i].kind).ents().last().1.path == path_slot(o.paths.active_spec()),
            !n.rs.store(s[i].kind).ents().last().1.path_datagram,
            n.rs.store(s[i].kind).ents().last().1.time == clamped(now, c.rs.clock()),
            n.rs.clock() == clamped(now, c.rs.clock()),
            c.rs.view().cc.contains_key(path_slot(o.paths.active_spec())),
            c.rs.view().cc[path_slot(o.paths.active_spec())].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM,
            c.rs.view().records_total < MAX_RECORDS,
            rec_left(n.rs.view()) < rec_left(c.rs.view()),
            rec_step_sent(c.rs.view(), n.rs.view(), s[i].kind, s[i].pn, clamped(now, c.rs.clock()), path_slot(o.paths.active_spec()), out_packet_len(s[i]) as u64,
                true, c.rs.view().probes_owed[sp(s[i].kind)] > 0),
        ensures
            ({
                let (v0, v1) = (o.rs.view(), n.rs.view());
                let q = path_slot(o.paths.active_spec());
                &&& v1.records_total == v0.records_total + n_elic(s.take(i + 1))
                &&& cwnd_gate(v1, q) == cwnd_gate(v0, q)
                &&& v1.cc[q].bytes_in_flight == v0.cc[q].bytes_in_flight + flight_len(s.take(i + 1))
                &&& v1.burst_sent <= v0.burst_sent + flight_len(s.take(i + 1))
                &&& rec_left(v1) + n_elic(s.take(i + 1)) <= rec_left(v0)
                &&& sent_more(sents(o.rs.ld().steps), sents(n.rs.ld().steps), s.take(i + 1), q, clamped(now, o.rs.clock()))
                &&& clamped(now, n.rs.clock()) == clamped(now, o.rs.clock())
            }),
    {
        reveal(Connection::unrec);
        reveal(Connection::rec_mid);
        lemma_n_elic_step(s, i);
        assert(o.unrec_at(s, i));
        lemma_more_step(sents(o.rs.ld().steps), sents(c.rs.ld().steps), sents(n.rs.ld().steps), s, i, path_slot(o.paths.active_spec()), clamped(now, o.rs.clock()));
        assert(out_packet_len(s[i]) <= MAX_DATAGRAM) by { lemma_flight_room(s, i); }
    }

    /// Packet `i` recorded.
    #[verifier::spinoff_prover]
    proof fn lemma_mid_step(o: Connection, c: Connection, n: Connection, s: Seq<SpecOutPacket>, i: int, now: u64)
        requires
            0 <= i < s.len(),
            o.unrec(s),
            Connection::rec_mid(o, c, s, i, now),
            elic(s[i]),
            n.pend@ == pend_with(c.pend@, s[i].kind, Multiset::empty()),
            rec_pushed(c.rs, n.rs, s[i].kind, s[i]),
            n.rs.store(s[i].kind).ents().last().1.path == path_slot(o.paths.active_spec()),
            !n.rs.store(s[i].kind).ents().last().1.path_datagram,
            n.rs.store(s[i].kind).ents().last().1.time == clamped(now, c.rs.clock()),
            n.rs.clock() == clamped(now, c.rs.clock()),
            c.rs.view().cc.contains_key(path_slot(o.paths.active_spec())),
            c.rs.view().cc[path_slot(o.paths.active_spec())].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM,
            c.rs.view().records_total < MAX_RECORDS,
            rec_left(n.rs.view()) < rec_left(c.rs.view()),
            rec_step_sent(c.rs.view(), n.rs.view(), s[i].kind, s[i].pn, clamped(now, c.rs.clock()), path_slot(o.paths.active_spec()), out_packet_len(s[i]) as u64,
                true, c.rs.view().probes_owed[sp(s[i].kind)] > 0),
        ensures
            Connection::rec_mid(o, n, s, i + 1, now),
    {
        hide(cwnd_gate);
        reveal(Connection::unrec);
        reveal(Connection::rec_mid);
        Connection::lemma_mid_sums(o, c, n, s, i, now);
        assert(o.unrec_at(s, i));
        let k = s[i].kind;
        let (v, w) = (c.rs.view(), n.rs.view());
        assert(w.backlog == v.backlog && w.space_gen == v.space_gen);
        assert(lost_pending(w) == lost_pending(v));
        assert forall|j: PacketKind| #[trigger] w.probes_owed[sp(j)] == o.rs.view().probes_owed[sp(j)] || probe_in(s, i + 1, j) by {
            if j == k {
                assert(s[i].kind == j && elic(s[i]));
            } else {
                assert(sp(j) != sp(k)) by {
                    match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                assert(w.probes_owed[sp(j)] == v.probes_owed[sp(j)]);
                lemma_probe_in(s, i, j);
            }
        }
        assert forall|j: int| i + 1 <= j < s.len() implies {
            &&& n.rs.store((#[trigger] s[j]).kind) == o.rs.store(s[j].kind)
            &&& numbered(o.rs.ld().steps, s[j].kind) ==> numbered(n.rs.ld().steps, s[j].kind)
            &&& pend_of(n.pend@, s[j].kind) == pend_of(o.pend@, s[j].kind)
            &&& w.probes_owed[sp(s[j].kind)] == o.rs.view().probes_owed[sp(s[j].kind)]
        } by {
            assert(sp(s[i].kind) < sp(s[j].kind));
            assert(n.rs.store(s[j].kind) == c.rs.store(s[j].kind));
        }
        assert forall|j: PacketKind| (forall|m: int| i + 1 <= m < s.len() ==> (#[trigger] s[m]).kind != j) implies #[trigger] pend_of(
            n.pend@,
            j,
        ) == Multiset::<PieceKey>::empty() by {
            if j != k {
                assert(pend_of(n.pend@, j) == pend_of(c.pend@, j));
            }
        }
    }

    /// Packet `i`, a lone ACK, needs no record.
    proof fn lemma_mid_skip(o: Connection, c: Connection, s: Seq<SpecOutPacket>, i: int, now: u64)
        requires
            0 <= i < s.len(),
            o.unrec(s),
            Connection::rec_mid(o, c, s, i, now),
            !elic(s[i]),
        ensures
            Connection::rec_mid(o, c, s, i + 1, now),
            !in_flight(s[i]),
    {
        reveal(Connection::unrec);
        reveal(Connection::rec_mid);
        assert(o.unrec_at(s, i));
        lemma_lone_ack(s[i]);
        lemma_n_elic_step(s, i);
        lemma_more_step(sents(o.rs.ld().steps), sents(c.rs.ld().steps), sents(c.rs.ld().steps), s, i, path_slot(o.paths.active_spec()), clamped(now, o.rs.clock()));
        assert forall|j: PacketKind| #[trigger] c.rs.view().probes_owed[sp(j)] == o.rs.view().probes_owed[sp(j)] || probe_in(s, i + 1, j) by {
            lemma_probe_in(s, i, j);
        }
        assert forall|j: PacketKind| (forall|m: int| i + 1 <= m < s.len() ==> (#[trigger] s[m]).kind != j) implies #[trigger] pend_of(
            c.pend@,
            j,
        ) == Multiset::<PieceKey>::empty() by {
            if j == s[i].kind {
                assert(pend_of(c.pend@, j) == pend_of(o.pend@, j));
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
    //# All probe packets sent on a PTO MUST be ack-eliciting.
    //
    //= https://www.rfc-editor.org/rfc/rfc9002#section-7
    //# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
    //# (see Appendix B.2) to be larger than the congestion window, unless
    //# the packet is sent on a PTO timer expiration (see Section 6.2) or
    //# when entering recovery (see Section 7.3.2).
    /// `c` counts the datagram `s` sent from `o`: every packet in flight has its record, with its length on the wire;
    /// the active path's `bytes_in_flight` grew by exactly their bytes; and unless a packet is an owed probe, the whole
    /// datagram fit `o`'s window and burst room (§7.7) with its padding. An owed probe is spent only on an ack-eliciting
    /// packet of its space (§6.2.4).
    pub(super) open(super) spec fn flight_counted(o: Connection, c: Connection, s: Seq<SpecOutPacket>, now: u64) -> bool {
        let (v0, v1) = (o.rs.view(), c.rs.view());
        let q = path_slot(o.paths.active_spec());
        &&& recorded(c.rs, s, s.len() as int)
        // Each record took its share of the burst limit or an owed probe.
        &&& rec_left(v1) + n_elic(s) <= rec_left(v0)
        &&& v1.cc[q].bytes_in_flight == v0.cc[q].bytes_in_flight + flight_len(s)
        &&& forall|i: int| 0 <= i < s.len() && in_flight(#[trigger] s[i]) && !o.probe_owed_spec(s[i].kind) ==> packets_len(s)
            <= gate_room(v0, q, s[i].frames.contains(SpecFrame::HandshakeDone))
        &&& probes_elicit(v0, v1, s)
        // The history of loss recovery took each of them, and nothing else (`conn_sent_counted`).
        &&& sent_more(sents(o.rs.ld().steps), sents(c.rs.ld().steps), s, q, clamped(now, o.rs.clock()))
    }

    /// `flight_counted` for the path datagram `d` sent from `o` (RFC 9000 Table 3 counts PATH_CHALLENGE and PATH_RESPONSE
    /// packets in flight; no text of RFC 9000 §8.2 or RFC 9002 §7 exempts them): its packet has its record, with its
    /// length on the wire and marked a path datagram's; the bytes in flight of the path it went on, and of no other, grew
    /// by exactly its bytes; it fit that path's window and the burst limit (§7.7), padding included, and spent no probe.
    pub(super) open(super) spec fn path_counted(o: Connection, c: Connection, d: SpecOutDatagram, now: u64) -> bool {
        let (v0, v1) = (o.rs.view(), c.rs.view());
        let n = out_datagram_len(d) as u64;
        let e = c.rs.store(PacketKind::OneRtt).ents().last();
        &&& d.packets.len() == 1
        &&& d.packets[0].kind is OneRtt
        &&& c.rs.store(PacketKind::OneRtt).ents().len() == o.rs.store(PacketKind::OneRtt).ents().len() + 1
        &&& e.0 == d.packets[0].pn
        &&& e.1.size == out_datagram_len(d)
        &&& e.1.path == path_slot(d.path)
        &&& e.1.path_datagram
        &&& v1.cc == v0.cc.insert(
            path_slot(d.path),
            SpecPathCc { bytes_in_flight: (v0.cc[path_slot(d.path)].bytes_in_flight + n) as u64, ..v0.cc[path_slot(d.path)] },
        )
        &&& v1.burst_sent == crate::recovery::sat_add(v0.burst_sent, n)
        &&& v1.probes_owed == v0.probes_owed
        &&& out_datagram_len(d) <= cc_room_spec(v0, path_slot(d.path))
        &&& sent_more(sents(o.rs.ld().steps), sents(c.rs.ld().steps), d.packets, path_slot(d.path), clamped(now, o.rs.clock()))
    }

    /// `conn_sent_counted` over the connection.
    pub(super) open(super) spec fn sent_counted(o: Connection, c: Connection, r: Option<OutDatagram>) -> bool {
        let (a, b) = (sents(o.rs.ld().steps), sents(c.rs.ld().steps));
        if o.phase_spec() is Open {
            match r {
                Some(d) => sent_more(a, b, d@.packets, path_slot(d@.path), clamped(c.now, o.rs.clock()))
                    && idle_sent(o.idle, c.idle, flying(d@.packets).len() > 0, c.now),
                None => c.phase_spec() is Open ==> b == a && c.idle == o.idle,
            }
        } else {
            b == a && c.idle == o.idle
        }
    }

    /// The pass is done: nothing is pending, and the datagram is counted.
    proof fn lemma_mid_end(o: Connection, c: Connection, s: Seq<SpecOutPacket>, now: u64)
        requires
            o.unrec(s),
            Connection::rec_mid(o, c, s, s.len() as int, now),
            recorded(c.rs, s, s.len() as int),
        ensures
            c.pend@ == pend_empty(),
            Connection::flight_counted(o, c, s, now),
    {
        reveal(Connection::unrec);
        reveal(Connection::rec_mid);
        assert(s.take(s.len() as int) =~= s);
        assert(pend_of(c.pend@, PacketKind::Initial) == c.pend@.i);
        assert(pend_of(c.pend@, PacketKind::Handshake) == c.pend@.h);
        assert(pend_of(c.pend@, PacketKind::OneRtt) == c.pend@.o);
        let (v0, v1) = (o.rs.view(), c.rs.view());
        assert forall|k: PacketKind| v0.probes_owed[sp(k)] > 0 && v1.probes_owed[sp(k)] == 0 implies #[trigger] probe_in(
            s,
            s.len() as int,
            k,
        ) by {
            assert(v1.probes_owed[sp(k)] == v0.probes_owed[sp(k)] || probe_in(s, s.len() as int, k));
        }
        assert forall|i: int| 0 <= i < s.len() && in_flight(#[trigger] s[i]) && !o.probe_owed_spec(s[i].kind) implies packets_len(s)
            <= gate_room(o.rs.view(), path_slot(o.paths.active_spec()), s[i].frames.contains(SpecFrame::HandshakeDone)) by {
            assert(o.unrec_at(s, i));
            if !elic(s[i]) {
                lemma_lone_ack(s[i]);
            }
        }
    }

    /// What recording leaves of `o`.
    pub(super) open(super) spec fn pass_kept(o: Connection, c: Connection, now: u64) -> bool {
        &&& Connection::tx_frame(o, c)
        &&& c.sends_kept(o)
        &&& c.recv_i == o.recv_i
        &&& c.recv_h == o.recv_h
        &&& c.recv_1 == o.recv_1
        &&& c.peer_cids == o.peer_cids
        &&& c.dues() == o.dues()
        &&& c.tx_timers(o, now)
        &&& Connection::streams_tx_in(o, c)
    }

    /// Packet `i` of the pass.
    #[verifier::spinoff_prover]
    fn record_at_b(&mut self, d: &OutDatagram, i: usize, now: u64, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            i < d@.packets.len(),
            o.unrec(d@.packets),
            old(self).wf(),
            Connection::rec_mid(o, *old(self), d@.packets, i as int, now),
            Connection::pass_kept(o, *old(self), now),
            built_sizes(old(self).rs, d@.packets),
            recorded(old(self).rs, d@.packets, i as int),
            old(bud).n() >= c_tx_com(),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_record(),
            final(self).lc == old(self).lc,
            final(self).wf(),
            Connection::rec_mid(o, *final(self), d@.packets, i + 1, now),
            Connection::pass_kept(o, *final(self), now),
            built_sizes(final(self).rs, d@.packets),
            recorded(final(self).rs, d@.packets, i + 1),
            old(bud).n() - final(bud).n() <= c_tx_com(),
            final(self).ctx_h == old(self).ctx_h,
            final(self).ctx_i == old(self).ctx_i,
    {
        hide(Connection::streams_tx_in);
        let ghost s = d@.packets;
        let p = &d.packets[i];
        proof {
            assert(s[i as int] == p@);
            assert(p.frames@.len() == p@.frames.len());
            assert forall|j: int| 0 <= j < p@.frames.len() implies p@.frames[j] == #[trigger] p.frames@[j]@ by {}
            assert forall|j: int| 0 <= j < p.frames@.len() implies p.frames@[j]@ == #[trigger] p@.frames[j] by {}
        }
        if is_ack_eliciting(p.frames.as_slice()) {
            let ghost c = *self;
            proof {
                Connection::lemma_tx_levels(o, c);
                c.lemma_active_flight();
                Connection::lemma_mid_ready(o, c, s, i as int, now);
            }
            let q = self.paths.active();
            self.commit_record_b(p, q, false, now, Tracked(bud));
            proof {
                Connection::lemma_mid_step(o, c, *self, s, i as int, now);
                assert(forall|a: int, b: int| 0 <= a < b < s.len() ==> sp((#[trigger] s[a]).kind) < sp((#[trigger] s[b]).kind)) by {
                    reveal(Connection::unrec);
                }
                lemma_built_push_rec(c.rs, self.rs, s, i as int);
                lemma_recorded_step(c.rs, self.rs, s, i as int);
                Connection::lemma_pns_trans(o, c, *self);
                assert(self.recv(PacketKind::Initial) == c.recv(PacketKind::Initial));
                assert(self.recv(PacketKind::Handshake) == c.recv(PacketKind::Handshake));
                assert(self.recv(PacketKind::OneRtt) == c.recv(PacketKind::OneRtt));
                Connection::lemma_tx_frame_trans(o, c, *self);
                self.lemma_tx_trans(c, o, now);
                Connection::lemma_tx_levels(c, *self);
                Connection::lemma_ended_same(c, *self);
                Connection::lemma_sent_pto(c, *self);
                Connection::lemma_stx_cut(c, *self);
                Connection::lemma_stx_in_trans(o, c, *self);
            }
        } else {
            proof {
                Connection::lemma_mid_skip(o, *self, s, i as int, now);
                lemma_recorded_step(self.rs, self.rs, s, i as int);
            }
        }
    }

    /// A packet sent leaves the PTO as it was: it reads the paths and their RTT estimates.
    proof fn lemma_sent_pto(o: Connection, c: Connection)
        requires
            Connection::tx_frame(o, c),
            o.rs_view() is Some == c.rs_view() is Some,
            o.rs_view() matches Some(v) ==> c.rs_view()->0.pto_count == v.pto_count && c.rs_view()->0.rtt == v.rtt,
        ensures
            c.pto_spec() <= o.pto_spec(),
    {
        reveal(Connection::tx_frame);
        o.lemma_pto_spec_kept(c);
    }

    /// The active path's slot and its bytes' bound (`rec_inv`).
    proof fn lemma_active_flight(&self)
        requires
            self.wf(),
        ensures
            self.paths.has(self.paths.active_spec()),
            self.rs.view().probes_owed.len() == 3,
            self.rs.view().cc.contains_key(path_slot(self.paths.active_spec())),
            self.rs.view().cc[path_slot(self.paths.active_spec())].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM,
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        self.paths.lemma_wf();
        self.rs.lemma_wf();
        crate::api_spec::evict::lemma_slots(self.paths.ids());
        assert(self.paths.ids().contains(self.paths.active_spec()));
    }

    /// The datagram is final: its ack-eliciting packets are recorded, each with its length (RFC 9002 A.5).
    pub(super) fn record_built_b(&mut self, d: &OutDatagram, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).initial_done(),
            old(self).unrec(d@.packets),
            d@.packets.len() <= 3,
            old(bud).n() >= 3 * c_tx_com(),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 3 * m_record(),
            final(self).wf(),
            final(self).settled(),
            Connection::pass_kept(*old(self), *final(self), now),
            built_sizes(final(self).rs, d@.packets),
            Connection::flight_counted(*old(self), *final(self), d@.packets, now),
            old(bud).n() - final(bud).n() <= 3 * c_tx_com(),
            crate::api_spec::crypto_log::dgram_below(d@, final(self).ctx_i.sent_end_spec() as nat, final(self).ctx_h.sent_end_spec() as nat),
    {
        hide(Connection::streams_tx_in);
        let ghost o = *self;
        let ghost s = d@.packets;
        proof {
            self.lemma_unrec_below(s);
            self.lemma_active_flight();
            Connection::lemma_mid_start(o, s, now);
            self.lemma_unrec_sizes(s);
            Connection::lemma_tx_frame_refl(o);
            self.lemma_tx_same(o, now);
            Connection::lemma_stx_cut(o, o);
        }
        let n = d.packets.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == d@.packets.len(),
                n <= 3,
                i <= n,
                o.unrec(d@.packets),
                self.wf(),
                Connection::rec_mid(o, *self, d@.packets, i as int, now),
                Connection::pass_kept(o, *self, now),
                self.ctx_h == o.ctx_h,
                self.ctx_i == o.ctx_i,
                built_sizes(self.rs, d@.packets),
                recorded(self.rs, d@.packets, i as int),
                old(bud).n() >= 3 * c_tx_com(),
                old(bud).n() - bud.n() <= i * c_tx_com(),
                sized() ==> bud.asked() <= old(bud).asked() + i * m_record(),
            decreases n - i,
        {
            proof {
                assert(i * c_tx_com() + c_tx_com() == (i + 1) * c_tx_com()) by (nonlinear_arith);
                assert((i + 1) * c_tx_com() <= 3 * c_tx_com()) by (nonlinear_arith)
                    requires
                        i + 1 <= 3,
                ;
            }
            self.record_at_b(d, i, now, Ghost(o), Tracked(bud));
            i += 1;
        }
        proof {
            assert(i * c_tx_com() <= 3 * c_tx_com()) by (nonlinear_arith)
                requires
                    i <= 3,
            ;
            Connection::lemma_mid_end(o, *self, s, now);
            Connection::lemma_tx_levels(o, *self);
        }
    }
}

} // verus!
