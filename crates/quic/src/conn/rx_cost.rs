//! The receive pipeline's cost, per frame kind. Each frame pays its own kind's cost
//! (`c_frame`), each packet its gate and record (`c_plain`), and the datagram once the streams its
//! frames open implicitly: those are charged to the peer's stream credit (`Streams::open_debt`), which no frame raises, so many frames cannot pay for
//! them twice. Exact sums, so work added to one kind of frame shows at `Connection::on_datagram_b`.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_c_accept, m_c_load, m_frags, sized};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::streams::{c_open, c_sframe};

verus! {

/// One frame's cost but the streams it opens: a CRYPTO frame's store (`on_crypto_c`), a stream-layer frame's lookup and
/// entry (`c_sframe`), an ACK's ranges on `rs` (`c_rs_ack`), a PATH_RESPONSE's reset of the path's slot, a CID frame's
/// lists and the walks after it (`c_new_cid`, `c_retire_cid`).
pub open spec fn c_frame(f: SpecFrame) -> nat {
    if is_stream_layer_frame(f) {
        c_sframe(f)
    } else {
        match f {
            SpecFrame::Crypto { data, .. } => c_crypto(data.len()),
            SpecFrame::Ack(a) => c_rs_ack(a.ranges.len()),
            SpecFrame::PathResponse(_) => crate::api::cost::x_rec(0),
            SpecFrame::NewConnectionId { .. } => c_new_cid(),
            SpecFrame::RetireConnectionId(_) => c_retire_cid(),
            _ => 0,
        }
    }
}

/// The frames' cost, and the walk's step to each.
pub open spec fn c_frames(fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        c_frames(fs.drop_last()) + 1 + c_frame(fs.last())
    }
}

/// The gate's cost before a packet is processed: its DCID among ours (`LocalCids::is_active`) and the duplicate check
/// (`RecvPns::is_duplicate`).
pub open spec fn c_gate() -> nat {
    crate::cid::c_lc_find() + c_rp_dup()
}

/// What follows a packet's frames in space `k` (`after_frames_b`): its number's place in the received ranges, the new
/// burst allowance (RFC 9002 §7.7), the pairs its DCID breaks (`note_peer_used`), an unused CID for its path
/// (`after_one_rtt`), and for a Handshake packet at most the Initial space's discard.
pub open spec fn c_record(k: PacketKind) -> nat {
    c_rp_add() + crate::api::cost::x_rec(0) + c_path_walk() + c_part() + super::cids::c_assign() + if k is Handshake {
        c_disc()
    } else {
        0
    }
}

/// One packet's cost: the step to it, the gate, two scans of its frames (`scan_frames_b`), its
/// frames, its record.
pub open spec fn c_plain(p: SpecPlain) -> nat {
    1 + c_gate() + 2 * p.frames.len() + c_frames(p.frames) + c_record(p.kind)
}

/// The packets' cost.
pub open spec fn c_plains(ps: Seq<SpecPlain>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        c_plains(ps.drop_last()) + c_plain(ps.last())
    }
}

/// `on_datagram`'s bound: the packets' cost, their buffers freed (`c_pdrop`), the fixed drops and copy (`c_dgfix`), the
/// error header's gate (`c_gate`), and once the streams the datagram may open (`c_open`).
pub open spec fn c_dgram(ps: Seq<SpecPlain>) -> nat {
    c_plains(ps) + c_pdrop(ps) + c_dgfix() + c_gate() + c_open()
}

/// A prefix costs no more, and one more frame adds its own.
pub proof fn lemma_c_frames_take(fs: Seq<SpecFrame>, i: int)
    requires
        0 <= i <= fs.len(),
    ensures
        c_frames(fs.take(i)) <= c_frames(fs),
        i < fs.len() ==> c_frames(fs.take(i + 1)) == c_frames(fs.take(i)) + 1 + c_frame(fs[i]),
    decreases fs.len() - i,
{
    if i < fs.len() {
        assert(fs.take(i + 1).drop_last() =~= fs.take(i));
        lemma_c_frames_take(fs, i + 1);
    } else {
        assert(fs.take(i) =~= fs);
    }
}

/// The cost, the CRYPTO bytes and the load of the first `i` packets and of the first `i + 1` (split from `on_counted_pkts_b`).
pub(super) proof fn lemma_takes(ps: Seq<SpecPlain>, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        c_plains(ps.take(i)) <= c_plains(ps) && c_plains(ps.take(i + 1)) <= c_plains(ps),
        c_plains(ps.take(i + 1)) == c_plains(ps.take(i)) + c_plain(ps[i]),
        plains_crypto(ps.take(i)) <= plains_crypto(ps) && plains_crypto(ps.take(i + 1)) <= plains_crypto(ps),
        plains_crypto(ps.take(i + 1)) == plains_crypto(ps.take(i)) + frames_crypto(ps[i].frames),
        plains_load(ps.take(i)) <= plains_load(ps) && plains_load(ps.take(i + 1)) <= plains_load(ps),
        plains_load(ps.take(i + 1)) == plains_load(ps.take(i)) + plain_load(ps[i]),
{
    lemma_plains_crypto_take(ps, i);
    lemma_plains_crypto_take(ps, i + 1);
    lemma_plains_load_take(ps, i);
    lemma_plains_load_take(ps, i + 1);
    lemma_c_plains_take(ps, i);
    lemma_c_plains_take(ps, i + 1);
}

/// A prefix costs no more, and one more packet adds its own.
pub proof fn lemma_c_plains_take(ps: Seq<SpecPlain>, i: int)
    requires
        0 <= i <= ps.len(),
    ensures
        c_plains(ps.take(i)) <= c_plains(ps),
        i < ps.len() ==> c_plains(ps.take(i + 1)) == c_plains(ps.take(i)) + c_plain(ps[i]),
    decreases ps.len() - i,
{
    if i < ps.len() {
        assert(ps.take(i + 1).drop_last() =~= ps.take(i));
        lemma_c_plains_take(ps, i + 1);
    } else {
        assert(ps.take(i) =~= ps);
    }
}

/// Each frame's cost, with the walk's step and the two scans', is within `c_unit()` per unit of its load.
proof fn lemma_frame_unit(f: SpecFrame)
    ensures
        c_frame(f) + 3 <= c_unit() * frame_load(f),
{
    let b = frame_bytes(f);
    assert(c_unit() * frame_load(f) == 18_000 * frame_load(f));
    crate::streams::lemma_map_costs();
    crate::api::cost::lemma_rec_cost_values();
    match f {
        SpecFrame::Crypto { data, .. } => lemma_c_crypto(data.len()),
        SpecFrame::Ack(a) => super::rec_ack::lemma_rs_ack_room(a.ranges.len()),
        SpecFrame::Stream { .. } => crate::streams::lemma_srx_stream(f),
        SpecFrame::NewConnectionId { .. } => assert(c_new_cid() <= 17_000) by (compute),
        SpecFrame::RetireConnectionId(_) => assert(c_retire_cid() <= 17_000) by (compute),
        SpecFrame::ResetStream { .. } | SpecFrame::StopSending { .. } => assert(c_sframe(f) <= 17_000) by (compute),
        _ => {},
    }
}

/// The frames' cost, with the two scans', is within `c_unit()` per unit of their load.
proof fn lemma_frames_unit(fs: Seq<SpecFrame>)
    ensures
        2 * fs.len() + c_frames(fs) <= c_unit() * frames_load(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_frames_unit(fs.drop_last());
        lemma_frame_unit(fs.last());
        assert(c_unit() * (frames_load(fs.drop_last()) + frame_load(fs.last())) == c_unit() * frames_load(fs.drop_last())
            + c_unit() * frame_load(fs.last())) by (nonlinear_arith);
    }
}

/// The packets' cost is within `c_unit()` per unit of their load: a packet's own unit pays its gate and record.
proof fn lemma_plains_unit(ps: Seq<SpecPlain>)
    ensures
        c_plains(ps) <= c_unit() * plains_load(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let p = ps.last();
        lemma_plains_unit(ps.drop_last());
        lemma_frames_unit(p.frames);
        crate::api::cost::lemma_rec_cost_values();
        assert(1 + c_gate() + c_rp_add() + crate::api::cost::x_rec(0) + c_path_walk() + c_part() + super::cids::c_assign() + c_disc() <= c_unit()) by (compute);
        assert(c_unit() * (plains_load(ps.drop_last()) + (1 + frames_load(p.frames))) == c_unit() * plains_load(
            ps.drop_last(),
        ) + c_unit() + c_unit() * frames_load(p.frames)) by (nonlinear_arith);
    }
}

/// `on_datagram`'s bound, linear in the load: `c_unit() + 4` per unit, and per datagram the streams it may open.
pub proof fn lemma_dgram_load(ps: Seq<SpecPlain>)
    ensures
        c_dgram(ps) <= c_unit() * plains_load(ps) + 4 * plains_load(ps) + c_dgfix() + c_gate() + c_open(),
{
    lemma_plains_unit(ps);
    lemma_pdrop(ps);
}

/// `on_datagram_b`'s budget fits `ConnApi::on_datagram`'s.
pub proof fn lemma_dgram_fits(ps: Seq<SpecPlain>)
    ensures
        c_dgram(ps) + c_open() <= crate::api::cost::x_conn(plains_load(ps)),
{
    lemma_dgram_load(ps);
    crate::api::cost::lemma_conn_cost_values();
    crate::streams::lemma_map_costs();
    let load = plains_load(ps);
    assert(c_unit() * load + 4 * load <= 0x4_0000 * load) by (nonlinear_arith)
        requires
            c_unit() == 18_000,
    ;
}

impl Connection {
    /// What the streams the peer may still open can cost (`Streams::open_debt`), 0 once the streams are gone.
    pub open(super) spec fn open_debt(&self) -> nat {
        match self.streams {
            Some(s) => s.open_debt(),
            None => 0,
        }
    }

    /// From `o` to `c`, `a0` to `a1` bytes asked: at most `x` more, with what the streams opened could ask for (`open_ask`).
    /// Opaque: the fns that walk packets have no rlimit to spare for its sums.
    #[verifier::opaque]
    pub open(super) spec fn asks_rx(o: Connection, a0: nat, c: Connection, a1: nat, x: nat) -> bool {
        sized() ==> a1 + c.open_ask() <= a0 + o.open_ask() + x
    }

    /// `asks_rx` where only the count moved, by `y` at most, and the streams are kept or gone.
    pub(super) proof fn lemma_asks_kept(o: Connection, a0: nat, c: Connection, a1: nat, y: nat)
        requires
            c.streams == o.streams || c.streams is None,
            a1 <= a0 + y,
        ensures
            forall|x: nat| y <= x ==> #[trigger] Connection::asks_rx(o, a0, c, a1, x),
    {
        reveal(Connection::asks_rx);
    }

    /// One after the other.
    pub(super) proof fn lemma_asks_then(o: Connection, a0: nat, m: Connection, a1: nat, c: Connection, a2: nat, x: nat, y: nat)
        requires
            Connection::asks_rx(o, a0, m, a1, x),
            Connection::asks_rx(m, a1, c, a2, y),
        ensures
            forall|z: nat| x + y <= z ==> #[trigger] Connection::asks_rx(o, a0, c, a2, z),
    {
        reveal(Connection::asks_rx);
    }

    /// A new path tried, and at most counted: its slots.
    pub(super) proof fn lemma_asks_new_path(o: Connection, a0: nat, c: Connection, a1: nat, p: SpecPlain)
        requires
            c.streams == o.streams,
            a1 <= a0 + crate::ask::m_new_path(),
        ensures
            Connection::asks_rx(o, a0, c, a1, m_c_load() * crate::crypto_count::plain_load(p)),
    {
        reveal(Connection::asks_rx);
    }

    /// The same, then the packet processed: within the packet's load, as `on_packet_b` leaves the path's share.
    pub(super) proof fn lemma_asks_gated(o: Connection, a0: nat, m: Connection, a1: nat, c: Connection, a2: nat, p: SpecPlain)
        requires
            m.streams == o.streams,
            a1 <= a0 + crate::ask::m_new_path(),
            Connection::asks_rx(m, a1, c, a2, (m_c_load() * crate::crypto_count::plain_load(p) - crate::ask::m_new_path()) as nat),
        ensures
            Connection::asks_rx(o, a0, c, a2, m_c_load() * crate::crypto_count::plain_load(p)),
    {
        reveal(Connection::asks_rx);
    }

    /// The same where the packet ended the connection: its frames alone ran, and the Initial space goes.
    pub(super) proof fn lemma_asks_ended(o: Connection, a0: nat, m: Connection, a1: nat, c: Connection, a2: nat, d: Connection, a3: nat, p: SpecPlain)
        requires
            m.streams == o.streams,
            a1 <= a0 + crate::ask::m_new_path(),
            Connection::asks_rx(m, a1, c, a2, m_c_load() * crate::crypto_count::frames_load(p.frames)),
            d.streams == c.streams || d.streams is None,
            a3 <= a2 + crate::conn::m_pns(),
        ensures
            Connection::asks_rx(o, a0, d, a3, m_c_load() * crate::crypto_count::plain_load(p)),
    {
        reveal(Connection::asks_rx);
    }

    /// Packet `i` of `ps` processed after the first `i`.
    pub(super) proof fn lemma_asks_packet(o: Connection, a0: nat, m: Connection, a1: nat, c: Connection, a2: nat, ps: Seq<SpecPlain>, i: int)
        requires
            0 <= i < ps.len(),
            Connection::asks_rx(o, a0, m, a1, plains_ask(ps, i)),
            Connection::asks_rx(m, a1, c, a2, m_c_load() * crate::crypto_count::plain_load(ps[i])),
        ensures
            Connection::asks_rx(o, a0, c, a2, plains_ask(ps, i + 1)),
            Connection::asks_rx(o, a0, c, a2, m_c_load() * crate::crypto_count::plains_load(ps)),
    {
        reveal(Connection::asks_rx);
        lemma_plains_ask(ps, i);
    }

    /// Making a connection asks for no more than `m_c_accept(0)`, and one just made has no stream to charge its first datagram for.
    pub(super) proof fn lemma_accept_ask()
        ensures
            forall|c: Connection| (#[trigger] c.streams_view()) is None ==> c.open_ask() == 0,
            sized() ==> m_conn_new() + crate::api::recovery::rec_new_ask() <= m_c_accept(0),
    {
        if sized() {
            super::asks::lemma_conn_asks();
        }
    }

    /// What the entries of those streams can ask for (`Streams::open_ask`).
    pub open(super) spec fn open_ask(&self) -> nat {
        match self.streams {
            Some(s) => s.open_ask(),
            None => 0,
        }
    }

    pub(super) proof fn lemma_conn_open_debt(&self)
        requires
            self.wf(),
        ensures
            self.open_debt() <= c_open(),
            self.open_ask() <= (max_entries() + 1) * crate::streams::entry_node(),
    {
        reveal(parts::wf_streams);
        assert(self.wf_streams());
        if let Some(s) = self.streams {
            Streams::lemma_open_debt(&s);
        }
    }
}

/// A frame asks for at most `m_c_load()` for each unit of its load, the streams it opens apart. The dearest is a STREAM frame of
/// one byte: two pages, the slots of its ring, its copy and six index nodes, 3,279 for a load of 2.
pub(super) proof fn lemma_frame_ask(f: SpecFrame)
    ensures
        m_c_load() * frame_load(f) >= 11 * crate::ask::m_cid() + 1280,
        sized() ==> 6 * crate::avl::node_bytes::<()>() + crate::streams::feed_ask(f) <= m_c_load() * frame_load(f),
        f matches SpecFrame::Crypto { data, .. } ==> m_frags(data.len()) <= m_c_load() * frame_load(f),
        f matches SpecFrame::Ack(a) ==> (sized() ==> super::rec_ack::ack_ask(a.ranges.len()) <= m_c_load() * frame_load(f)),
{
    if sized() {
        lemma_sized();
        if let SpecFrame::Ack(a) = f {
            let z = super::rec_ack::range_ask();
            assert((a.ranges.len() + 2) * z <= (a.ranges.len() + 2) * 208) by (nonlinear_arith)
                requires
                    z <= 208,
            ;
        }
    }
}

/// What the first `i` frames of `fs` may ask for. Opaque, for the walks' rlimit.
#[verifier::opaque]
pub(super) open spec fn frames_ask(fs: Seq<SpecFrame>, i: int) -> nat {
    m_c_load() * frames_load(fs.take(i))
}

/// Nothing at the start, the next frame's share at each step, and no more than the whole at any of them.
pub(super) proof fn lemma_frames_ask(fs: Seq<SpecFrame>, i: int)
    requires
        0 <= i <= fs.len(),
    ensures
        frames_ask(fs, 0) == 0,
        frames_ask(fs, i) <= m_c_load() * frames_load(fs),
        i < fs.len() ==> frames_ask(fs, i + 1) == frames_ask(fs, i) + m_c_load() * frame_load(fs[i]),
        i < fs.len() ==> frames_ask(fs, i + 1) <= m_c_load() * frames_load(fs),
{
    reveal(frames_ask);
    crate::crypto_count::lemma_frames_load_take(fs, i);
    if i < fs.len() {
        crate::crypto_count::lemma_frames_load_take(fs, i + 1);
    }
    assert(fs.take(0) =~= Seq::<SpecFrame>::empty());
}

/// What the first `i` packets of `ps` may ask for. Opaque, for the walk's rlimit.
#[verifier::opaque]
pub(super) open spec fn plains_ask(ps: Seq<SpecPlain>, i: int) -> nat {
    m_c_load() * crate::crypto_count::plains_load(ps.take(i))
}

pub(super) proof fn lemma_plains_ask(ps: Seq<SpecPlain>, i: int)
    requires
        0 <= i <= ps.len(),
    ensures
        plains_ask(ps, 0) == 0,
        plains_ask(ps, i) <= m_c_load() * crate::crypto_count::plains_load(ps),
        i < ps.len() ==> plains_ask(ps, i + 1) == plains_ask(ps, i) + m_c_load() * crate::crypto_count::plain_load(ps[i]),
        i < ps.len() ==> plains_ask(ps, i + 1) <= m_c_load() * crate::crypto_count::plains_load(ps),
{
    reveal(plains_ask);
    crate::crypto_count::lemma_plains_load_take(ps, i);
    if i < ps.len() {
        crate::crypto_count::lemma_plains_load_take(ps, i + 1);
    }
    assert(ps.take(0) =~= Seq::<SpecPlain>::empty());
}

} // verus!
