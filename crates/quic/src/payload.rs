//! QUIC packet payloads (RFC 9000 §12.4, §12.5): a payload is a sequence of whole frames,
//! and each packet type admits only some frame types.
use vstd::prelude::*;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use vstd::slice::slice_subrange;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::ack::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_frame_bufs, m_frame_list, m_payload, sized};
use crate::codes::*;
use crate::frame::*;

verus! {

/// The packet types whose payloads carry frames. 0-RTT is absent: a server discards 0-RTT
/// packets before reading their payload.
#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum PacketKind {
    Initial,
    Handshake,
    OneRtt,
}

// =============================================================================
// RFC 9000 transcription
// =============================================================================

// RFC 9000 Table 3, "Pkts" and "Spec" columns (I Initial, H Handshake, 0 0-RTT, 1 1-RTT;
// "ih": only type 0x1c in Initial or Handshake):
//
//   0x00       PADDING              IH01  NP
//   0x01       PING                 IH01
//   0x02-0x03  ACK                  IH_1  NC
//   0x04       RESET_STREAM         __01
//   0x05       STOP_SENDING         __01
//   0x06       CRYPTO               IH_1
//   0x07       NEW_TOKEN            ___1
//   0x08-0x0f  STREAM               __01  F
//   0x10       MAX_DATA             __01
//   0x11       MAX_STREAM_DATA      __01
//   0x12-0x13  MAX_STREAMS          __01
//   0x14       DATA_BLOCKED         __01
//   0x15       STREAM_DATA_BLOCKED  __01
//   0x16-0x17  STREAMS_BLOCKED      __01
//   0x18       NEW_CONNECTION_ID    __01  P
//   0x19       RETIRE_CONNECTION_ID __01
//   0x1a       PATH_CHALLENGE       __01  P
//   0x1b       PATH_RESPONSE        ___1  P
//   0x1c-0x1d  CONNECTION_CLOSE     ih01  N
//   0x1e       HANDSHAKE_DONE       ___1
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.4
//# Note
//# that all frames can appear in 1-RTT packets.  An endpoint MUST treat
//# receipt of a frame in a packet type that is not permitted as a
//# connection error of type PROTOCOL_VIOLATION.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.4
//# The payload of this packet contains CRYPTO frames and could contain
//# PING, PADDING, or ACK frames.  Handshake packets MAY contain
//# CONNECTION_CLOSE frames of type 0x1c.  Endpoints MUST treat receipt
//# of Handshake packets with other frames as a connection error of type
//# PROTOCOL_VIOLATION.
/// Whether a frame of type `ty` may appear in a packet of kind `k`.
pub open spec fn frame_permitted(ty: u64, k: PacketKind) -> bool {
    match k {
        PacketKind::OneRtt => ty <= FRAME_HANDSHAKE_DONE,
        _ => ty == FRAME_PADDING || ty == FRAME_PING || ty == FRAME_ACK || ty == FRAME_ACK_ECN
            || ty == FRAME_CRYPTO || ty == FRAME_CONNECTION_CLOSE,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.4
//# N:   Packets containing only frames with this marking are not ack-
//# eliciting; see Section 13.2.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2
//# However,
//# only ack-eliciting packets cause an ACK frame to be sent within the
//# maximum ack delay.
/// Whether a frame of type `ty` makes its packet ack-eliciting (Table 3 "N" is unmarked).
pub open spec fn ack_eliciting(ty: u64) -> bool {
    !(ty == FRAME_PADDING || ty == FRAME_ACK || ty == FRAME_ACK_ECN || ty
        == FRAME_CONNECTION_CLOSE || ty == FRAME_CONNECTION_CLOSE_APP)
}

/// Some frame of `fs` makes its packet ack-eliciting (RFC 9000 §13.2).
pub open spec fn frames_elicit(fs: Seq<SpecFrame>) -> bool {
    exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]))
}

/// The frames from offset `p` to the end of `b`, PADDING dropped, as a server receives them
/// in a packet of kind `k`. Each frame's type is judged (unknown, then not permitted) before
/// its body is read, and the first error wins.
pub open spec fn rfc_frames(b: Seq<u8>, p: int, k: PacketKind) -> Result<Seq<SpecFrame>, u64>
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
{
    if p >= b.len() {
        Ok(Seq::empty())
    } else {
        let c = b.skip(p);
        match rfc_frame_type(c) {
            Err(e) => Err(e),
            Ok((ty, n)) => if ty > FRAME_HANDSHAKE_DONE {
                Err(FRAME_ENCODING_ERROR)
            } else if !frame_permitted(ty, k) {
                Err(PROTOCOL_VIOLATION)
            } else {
                match rfc_frame_body(ty, c.skip(n as int)) {
                    Err(e) => Err(e),
                    Ok((f, m)) => match rfc_frames(b, p + n + m, k) {
                        Err(e) => Err(e),
                        Ok(fs) => Ok(
                            if f is Padding {
                                fs
                            } else {
                                seq![f] + fs
                            },
                        ),
                    },
                }
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.4
//# An endpoint MUST treat receipt of a packet containing no frames as a
//# connection error of type PROTOCOL_VIOLATION.
/// A packet payload of kind `k` as a server receives it: its frames, PADDING dropped.
pub open spec fn rfc_payload(b: Seq<u8>, k: PacketKind) -> Result<Seq<SpecFrame>, u64> {
    if b.len() == 0 {
        Err(PROTOCOL_VIOLATION)
    } else {
        rfc_frames(b, 0, k)
    }
}

// =============================================================================
// Serialization specs
// =============================================================================

/// The frames written one after another.
pub open spec fn spec_frames_bytes(fs: Seq<SpecFrame>) -> Seq<u8>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        spec_frame_bytes(fs[0]) + spec_frames_bytes(fs.skip(1))
    }
}

/// `fs` without its PADDING frames.
pub open spec fn non_padding(fs: Seq<SpecFrame>) -> Seq<SpecFrame>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else if fs[0] is Padding {
        non_padding(fs.skip(1))
    } else {
        seq![fs[0]] + non_padding(fs.skip(1))
    }
}

/// The frames a payload of kind `k` may carry, as `serialize_payload` requires them.
pub open spec fn frames_sendable(fs: Seq<SpecFrame>, k: PacketKind) -> bool {
    forall|i: int|
        0 <= i < fs.len() ==> frame_wf(#[trigger] fs[i]) && frame_permitted(
            spec_frame_type(fs[i]),
            k,
        )
}

/// What every frame `rfc_payload` accepts satisfies: sendable in a packet of kind `k`, and
/// neither HANDSHAKE_DONE (rejected on receipt) nor PADDING (dropped).
pub open spec fn frames_received(fs: Seq<SpecFrame>, k: PacketKind) -> bool {
    &&& frames_sendable(fs, k)
    &&& forall|i: int|
        0 <= i < fs.len() ==> !(#[trigger] fs[i] is HandshakeDone) && !(fs[i] is Padding)
}

/// `n` PADDING frames.
pub open spec fn paddings(n: nat) -> Seq<SpecFrame> {
    Seq::new(n, |i: int| SpecFrame::Padding)
}

/// The exec frames as spec values.
pub open spec fn frames_view(fs: Seq<Frame>) -> Seq<SpecFrame> {
    fs.map_values(|f: Frame| f@)
}

/// `r` with `acc` in front of its frames.
pub open spec fn prepend(acc: Seq<SpecFrame>, r: Result<Seq<SpecFrame>, u64>) -> Result<
    Seq<SpecFrame>,
    u64,
> {
    match r {
        Ok(fs) => Ok(acc + fs),
        Err(e) => Err(e),
    }
}

// =============================================================================
// Proofs
// =============================================================================

/// A frame's type reads back in front of its body, and the body is what follows it (split from `lemma_frame_step` for the
/// rlimit: here the frame's codec is out of sight).
proof fn lemma_type_step(ty: u64, body: Seq<u8>, tail: Seq<u8>)
    requires
        ty <= FRAME_HANDSHAKE_DONE,
    ensures
        rfc_frame_type(spec_varint(ty) + body + tail) == Ok::<(u64, nat), u64>((ty, spec_varint(ty).len())),
        (spec_varint(ty) + body + tail).skip(spec_varint(ty).len() as int) == body + tail,
{
    let c = spec_varint(ty) + body + tail;
    assert(c =~= spec_varint(ty) + (body + tail));
    theorem_serialize_matches_rfc(ty);
    lemma_skip0(c);
    lemma_varint_at(c, 0, ty, body + tail);
}

/// One frame written in front of `tail` reads back: its type, then its body.
proof fn lemma_frame_step(f: SpecFrame, tail: Seq<u8>, k: PacketKind)
    requires
        frame_wf(f),
        frame_permitted(spec_frame_type(f), k),
        !(f is HandshakeDone),
    ensures
        ({
            let c = spec_frame_bytes(f) + tail;
            let ty = spec_frame_type(f);
            let n = spec_varint(ty).len();
            &&& ty <= FRAME_HANDSHAKE_DONE
            &&& n <= spec_frame_bytes(f).len()
            &&& rfc_frame_type(c) == Ok::<(u64, nat), u64>((ty, n))
            &&& rfc_frame_body(ty, c.skip(n as int)) == Ok::<(SpecFrame, nat), u64>(
                (f, (spec_frame_bytes(f).len() - n) as nat),
            )
        }),
{
    assert(spec_frame_type(f) <= FRAME_HANDSHAKE_DONE);
    lemma_type_step(spec_frame_type(f), spec_frame_body(f), tail);
    theorem_frame_roundtrip(f, tail);
}

/// The frames written after any prefix `pre` parse back from the end of `pre`.
proof fn lemma_frames_rt(pre: Seq<u8>, fs: Seq<SpecFrame>, k: PacketKind)
    requires
        frames_sendable(fs, k),
        forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is HandshakeDone),
    ensures
        rfc_frames(pre + spec_frames_bytes(fs), pre.len() as int, k) == Ok::<
            Seq<SpecFrame>,
            u64,
        >(non_padding(fs)),
    decreases fs.len(),
{
    hide(rfc_frame_type);
    hide(rfc_frame_body);
    hide(spec_frame_bytes);
    hide(spec_frame_type);
    hide(frame_wf);
    hide(frame_permitted);
    let b = pre + spec_frames_bytes(fs);
    if fs.len() == 0 {
        assert(b.len() == pre.len());
    } else {
        let f = fs[0];
        let rest = fs.skip(1);
        let fb = spec_frame_bytes(f);
        let tail = spec_frames_bytes(rest);
        assert(frame_wf(fs[0]) && frame_permitted(spec_frame_type(fs[0]), k));
        assert(!(fs[0] is HandshakeDone));
        assert(b.skip(pre.len() as int) =~= fb + tail);
        lemma_frame_step(f, tail, k);
        wire::varint::lemma_serialize_bytes(spec_frame_type(f));
        assert(frames_sendable(rest, k)) by {
            assert forall|i: int| 0 <= i < rest.len() implies frame_wf(#[trigger] rest[i])
                && frame_permitted(spec_frame_type(rest[i]), k) by {
                assert(rest[i] == fs[i + 1]);
            }
        }
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is HandshakeDone) by {
            assert(rest[i] == fs[i + 1]);
        }
        lemma_frames_rt(pre + fb, rest, k);
        assert(b =~= (pre + fb) + tail);
    }
}

/// Parsing what `serialize_payload` wrote recovers the frames, PADDING dropped.
/// HANDSHAKE_DONE is excluded: a server sends it but rejects it.
pub proof fn theorem_payload_roundtrip(fs: Seq<SpecFrame>, k: PacketKind)
    requires
        fs.len() >= 1,
        frames_sendable(fs, k),
        forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is HandshakeDone),
    ensures
        rfc_payload(spec_frames_bytes(fs), k) == Ok::<Seq<SpecFrame>, u64>(non_padding(fs)),
{
    let b = spec_frames_bytes(fs);
    assert(frame_wf(fs[0]) && frame_permitted(spec_frame_type(fs[0]), k));
    lemma_frame_step(fs[0], Seq::empty(), k);
    theorem_serialize_matches_rfc(spec_frame_type(fs[0]));
    assert(b.len() >= 1);
    lemma_frames_rt(Seq::empty(), fs, k);
    assert(Seq::<u8>::empty() + b =~= b);
}

/// The frames from offset `p` on are `frames_received`; every failure is
/// FRAME_ENCODING_ERROR or PROTOCOL_VIOLATION.
proof fn lemma_frames_received(b: Seq<u8>, p: int, k: PacketKind)
    requires
        0 <= p,
    ensures
        rfc_frames(b, p, k) matches Ok(fs) ==> frames_received(fs, k),
        rfc_frames(b, p, k) matches Err(e) ==> e == FRAME_ENCODING_ERROR || e == PROTOCOL_VIOLATION,
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
{
    if p < b.len() {
        let c = b.skip(p);
        lemma_decode_len_bounds(c);
        if let Ok((ty, n)) = rfc_frame_type(c) {
            if ty <= FRAME_HANDSHAKE_DONE && frame_permitted(ty, k) {
                lemma_frame_body_received(ty, c.skip(n as int));
                if let Ok((f, m)) = rfc_frame_body(ty, c.skip(n as int)) {
                    lemma_frames_received(b, p + n + m, k);
                    if let Ok(fs) = rfc_frames(b, p + n + m, k) {
                        if !(f is Padding) {
                            assert(frame_permitted(spec_frame_type(f), k));
                            let r = seq![f] + fs;
                            assert forall|i: int| 0 <= i < r.len() implies frame_wf(#[trigger] r[i])
                                && frame_permitted(spec_frame_type(r[i]), k) && !(r[i] is HandshakeDone)
                                && !(r[i] is Padding) by {
                                if i > 0 {
                                    assert(r[i] == fs[i - 1]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Every frame a server accepts in a packet of kind `k` is well-formed, permitted in `k`,
/// and neither HANDSHAKE_DONE nor PADDING: the facts 3c and 3d need from a parse, and the
/// precondition `serialize_payload` and `theorem_payload_roundtrip` ask of their frames.
pub proof fn theorem_payload_received_wf(b: Seq<u8>, k: PacketKind)
    ensures
        rfc_payload(b, k) matches Ok(fs) ==> frames_received(fs, k),
{
    lemma_frames_received(b, 0, k);
}

/// Every payload a server rejects is FRAME_ENCODING_ERROR or PROTOCOL_VIOLATION.
pub proof fn theorem_payload_error_codes(b: Seq<u8>, k: PacketKind)
    ensures
        rfc_payload(b, k) matches Err(e) ==> e == FRAME_ENCODING_ERROR || e == PROTOCOL_VIOLATION,
{
    lemma_frames_received(b, 0, k);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.4
//# An endpoint MUST treat receipt of a packet containing no frames as a
//# connection error of type PROTOCOL_VIOLATION.
/// Rule 5: a payload is refused only with the code `rfc_payload` gives it: no frames, a frame not permitted in `k`, or
/// a frame's own error (RFC 9000 §12.4, §20.1).
pub open spec fn allowed_payload_err(b: Seq<u8>, k: PacketKind, e: u64) -> bool {
    rfc_payload(b, k) == Err::<Seq<SpecFrame>, u64>(e)
}

/// `allowed_payload_err` is not vacuous: no payload is refused with another code.
pub proof fn lemma_allowed_payload_err_rejects(b: Seq<u8>, k: PacketKind, e: u64)
    requires
        e != FRAME_ENCODING_ERROR,
        e != PROTOCOL_VIOLATION,
    ensures
        !allowed_payload_err(b, k, e),
{
    theorem_payload_error_codes(b, k);
}

/// PADDING frames are zero bytes and drop out of `non_padding`.
proof fn lemma_paddings(fs: Seq<SpecFrame>, n: nat)
    ensures
        spec_frames_bytes(fs + paddings(n)) == spec_frames_bytes(fs) + Seq::new(n, |i: int| 0u8),
        non_padding(fs + paddings(n)) == non_padding(fs),
    decreases fs.len() + n,
{
    let z = Seq::new(n, |i: int| 0u8);
    if fs.len() > 0 {
        lemma_paddings(fs.skip(1), n);
        assert((fs + paddings(n)).skip(1) =~= fs.skip(1) + paddings(n));
        assert((fs + paddings(n))[0] == fs[0]);
        assert(spec_frame_bytes(fs[0]) + (spec_frames_bytes(fs.skip(1)) + z) =~= (spec_frame_bytes(
            fs[0],
        ) + spec_frames_bytes(fs.skip(1))) + z);
    } else if n > 0 {
        lemma_paddings(fs, (n - 1) as nat);
        let z1 = Seq::new((n - 1) as nat, |i: int| 0u8);
        assert(fs + paddings(n) =~= paddings(n));
        assert(fs + paddings((n - 1) as nat) =~= paddings((n - 1) as nat));
        assert(paddings(n).skip(1) =~= paddings((n - 1) as nat));
        assert(paddings(n)[0] is Padding);
        lemma_serialize_bytes(0);
        assert(spec_frame_bytes(SpecFrame::Padding) =~= seq![0u8]);
        assert(seq![0u8] + z1 =~= z);
        assert(spec_frames_bytes(fs) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + z =~= z);
        assert(Seq::<u8>::empty() + z1 =~= z1);
    } else {
        assert(fs + paddings(n) =~= fs);
        assert(spec_frames_bytes(fs) + z =~= spec_frames_bytes(fs));
    }
}

/// `theorem_payload_roundtrip` with `n` PADDING frames appended: the payload is the frames'
/// bytes followed by `n` zero bytes, and it parses back to the same frames.
pub proof fn theorem_payload_padded(fs: Seq<SpecFrame>, n: nat, k: PacketKind)
    requires
        fs.len() + n >= 1,
        frames_sendable(fs, k),
        forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is HandshakeDone),
    ensures
        spec_frames_bytes(fs + paddings(n)) == spec_frames_bytes(fs) + Seq::new(n, |i: int| 0u8),
        non_padding(fs + paddings(n)) == non_padding(fs),
        rfc_payload(spec_frames_bytes(fs) + Seq::new(n, |i: int| 0u8), k) == Ok::<
            Seq<SpecFrame>,
            u64,
        >(non_padding(fs)),
{
    let g = fs + paddings(n);
    lemma_paddings(fs, n);
    assert forall|i: int| 0 <= i < g.len() implies frame_wf(#[trigger] g[i]) && frame_permitted(
        spec_frame_type(g[i]),
        k,
    ) && !(g[i] is HandshakeDone) by {
        if i < fs.len() {
            assert(g[i] == fs[i]);
        } else {
            assert(g[i] == paddings(n)[i - fs.len()]);
        }
    }
    theorem_payload_roundtrip(g, k);
}

// =============================================================================
// Executable code
// =============================================================================

/// Whether a frame of type `ty` may appear in a packet of kind `k`.
pub fn is_frame_permitted(ty: u64, k: PacketKind) -> (r: bool)
    ensures
        r == frame_permitted(ty, k),
{
    match k {
        PacketKind::OneRtt => ty <= FRAME_HANDSHAKE_DONE,
        _ => ty == FRAME_PADDING || ty == FRAME_PING || ty == FRAME_ACK || ty == FRAME_ACK_ECN
            || ty == FRAME_CRYPTO || ty == FRAME_CONNECTION_CLOSE,
    }
}

/// Whether a packet carrying `frames` is ack-eliciting: some frame is not PADDING, ACK or
/// CONNECTION_CLOSE.
pub fn is_ack_eliciting(frames: &[Frame]) -> (r: bool)
    ensures
        r == exists|i: int|
            0 <= i < frames.len() && ack_eliciting(spec_frame_type(#[trigger] frames@[i]@)),
{
    let mut i: usize = 0;
    while i < frames.len()
        invariant
            i <= frames.len(),
            forall|j: int|
                0 <= j < i ==> !ack_eliciting(spec_frame_type(#[trigger] frames@[j]@)),
        decreases frames.len() - i,
    {
        let ty = frame_type_of(&frames[i]);
        if !(ty == FRAME_PADDING || ty == FRAME_ACK || ty == FRAME_ACK_ECN || ty
            == FRAME_CONNECTION_CLOSE || ty == FRAME_CONNECTION_CLOSE_APP) {
            return true;
        }
        i += 1;
    }
    false
}

/// The frames a packet's list has room for before `parse_payload` makes one for the whole payload.
pub const FEW_FRAMES: usize = 16;

/// `more_room`'s cost: two lists made (a unit a slot and one more each), four operations a frame, and the two old lists'
/// slots and frees.
pub open spec fn c_more_room(n: nat, c: nat) -> nat {
    c + 7 * n + 4
}

/// A list of `c` frame slots takes at most 88 bytes each.
proof fn lemma_frame_slots(c: nat)
    ensures
        sized() ==> c * byteq::capvec::slot_bytes::<Frame>() <= 88 * c,
{
    if sized() {
        lemma_sized();
        assert(c * byteq::capvec::slot_bytes::<Frame>() <= 88 * c) by (nonlinear_arith)
            requires
                byteq::capvec::slot_bytes::<Frame>() <= 88,
        ;
    }
}

/// `v`'s frames, which fill it, in a list of `c` slots, in order: two moves each.
fn more_room(v: CapVec<Frame>, c: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (CapVec<Frame>, Ghost<nat>))
    requires
        v.wf(),
        v@.len() == v.cap() <= c,
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + 88 * (v@.len() + c),
        r.0.wf(),
        r.0@ == v@,
        r.0.cap() == c,
        r.1@ == c_more_room(v@.len(), c as nat),
{
    let mut v = v;
    let ghost s = v@;
    let n = v.len();
    let mut rev: CapVec<Frame> = CapVec::new(n);
    proof {
        bud.ask(n as nat * byteq::capvec::slot_bytes::<Frame>());
        lemma_frame_slots(n as nat);
    }
    let ghost asked1 = bud.asked();
    let mut i: usize = 0;
    while i < n
        invariant
            bud.asked() == asked1,
            bud.n() == old(bud).n(),
            v.wf(),
            rev.wf(),
            rev.cap() == n,
            i <= n == s.len(),
            v@ == s.take(n - i),
            rev@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] rev@[j] == s[n - 1 - j],
        decreases n - i,
    {
        if let Some(f) = CapVec::pop(&mut v) {
            rev.push(f);
        }
        proof {
            assert(s.take(n - i).drop_last() =~= s.take(n - i - 1));
        }
        i += 1;
    }
    let mut r: CapVec<Frame> = CapVec::new(c);
    proof {
        bud.ask(c as nat * byteq::capvec::slot_bytes::<Frame>());
        lemma_frame_slots(c as nat);
    }
    let mut k: usize = 0;
    while k < n
        invariant
            rev.wf(),
            r.wf(),
            r.cap() == c,
            k <= n <= c,
            n == s.len(),
            rev@.len() == n - k,
            forall|j: int| 0 <= j < n - k ==> #[trigger] rev@[j] == s[n - 1 - j],
            r@ == s.take(k as int),
        decreases n - k,
    {
        if let Some(f) = CapVec::pop(&mut rev) {
            r.push(f);
        }
        proof {
            assert(s.take(k + 1) =~= s.take(k as int).push(s[k as int]));
        }
        k += 1;
    }
    proof {
        assert(r@ =~= s);
    }
    (r, Ghost(c_more_room(s.len(), c as nat)))
}

/// `parse_payload`'s cost on `n` bytes, linear: the frame list's slots three times (made, cut to length or dropped), and
/// per frame, which takes a byte at least, its type, its fields, its push and the free of its buffer.
pub open spec fn c_payload(n: nat) -> nat {
    120 * n + 100
}

/// A frame joins the list before it.
proof fn lemma_prepend_push(a: Seq<SpecFrame>, f: SpecFrame, r: Result<Seq<SpecFrame>, u64>)
    ensures
        prepend(a, prepend(seq![f], r)) == prepend(a.push(f), r),
{
    if let Ok(fs) = r {
        assert(a + (seq![f] + fs) =~= a.push(f) + fs);
    }
}

/// Adds `f` to `v`, a list of `room` slots, moved first to one of `c` slots if it is full. The move's cost, if any.
fn push_frame(v: CapVec<Frame>, room: usize, f: Frame, c: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (CapVec<Frame>, usize, Ghost<nat>))
    requires
        v.wf(),
        v.cap() == room,
        v@.len() <= room,
        v@.len() < c,
        room == c || room == FEW_FRAMES < c,
    ensures
        final(bud).n() == old(bud).n(),
        r.1 == room ==> final(bud).asked() == old(bud).asked(),
        sized() ==> final(bud).asked() <= old(bud).asked() + if r.1 == room { 0 } else { 88 * (FEW_FRAMES + c) },
        r.0.wf(),
        r.0@ == v@.push(f),
        r.0.cap() == r.1,
        r.0@.len() <= r.1,
        r.1 == c || r.1 == room,
        r.2@ == if r.1 == room { 0 } else { c_more_room(FEW_FRAMES as nat, c as nat) },
{
    let ghost s = v@;
    if v.len() < room {
        let mut v = v;
        v.push(f);
        assert(v@ =~= s.push(f));
        return (v, room, Ghost(0));
    }
    let (mut o, Ghost(w)) = more_room(v, c, Tracked(bud));
    o.push(f);
    assert(o@ =~= s.push(f));
    (o, c, Ghost(w))
}

/// No frame is left at the payload's end.
proof fn lemma_frames_end(b: Seq<u8>, k: PacketKind)
    ensures
        rfc_frames(b, b.len() as int, k) == Ok::<Seq<SpecFrame>, u64>(Seq::empty()),
{
}

/// The frames from offset `p + q` on are those from `q` on of what follows `p`.
proof fn lemma_frames_skip(b: Seq<u8>, p: int, q: int, k: PacketKind)
    requires
        0 <= p <= b.len(),
        0 <= q,
    ensures
        rfc_frames(b.skip(p), q, k) == rfc_frames(b, p + q, k),
    decreases (if p + q < b.len() {
        b.len() - p - q
    } else {
        0
    }),
{
    hide(rfc_frame_body);
    if p + q < b.len() {
        assert(b.skip(p).skip(q) =~= b.skip(p + q));
        let c = b.skip(p + q);
        if let Ok((ty, n)) = rfc_frame_type(c) {
            lemma_decode_len_bounds(c);
            if let Ok((_, m)) = rfc_frame_body(ty, c.skip(n as int)) {
                lemma_frames_skip(b, p, q + n + m, k);
            }
        }
    }
}

/// The whole frame at offset `p` of a payload of kind `k`, judged as `rfc_frames` does, with the bytes it took. Its cost: its
/// type's and its body's.
fn next_frame(b: &[u8], p: usize, k: PacketKind, Tracked(bud): Tracked<&mut Budget>) -> (r: (Result<(Frame, usize), u64>, Ghost<nat>))
    requires
        p < b.len(),
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_frame_bufs(match r.0 {
            Ok((_, n)) => n as nat,
            Err(_) => (b.len() - p) as nat,
        }),
        match r.0 {
            Ok((f, n)) => {
                &&& 1 <= n <= b.len() - p
                &&& r.1@ <= c_type() + c_body((n - 1) as nat)
                &&& rfc_frames(b@, p as int, k) == if f@ is Padding {
                    rfc_frames(b@, p + n, k)
                } else {
                    prepend(seq![f@], rfc_frames(b@, p + n, k))
                }
            },
            Err(e) => rfc_frames(b@, p as int, k) == Err::<Seq<SpecFrame>, u64>(e) && r.1@ <= c_type() + c_body(
                (b.len() - p) as nat,
            ),
        },
        r.0 matches Err(e) ==> allowed_payload_err(b@.skip(p as int), k, e),
{
    hide(rfc_varint_decode);
    hide(rfc_frame_body);
    let c = slice_subrange(b, p, b.len());
    proof {
        lemma_frames_skip(b@, p as int, 0, k);
        assert(c@ =~= b@.skip(p as int));
    }
    let (x, Ghost(wt)) = parse_frame_type(c);
    let (ty, n) = match x {
        Ok(x) => x,
        Err(e) => return (Err(e), Ghost(wt)),
    };
    proof {
        lemma_decode_len_bounds(c@);
    }
    if ty > FRAME_HANDSHAKE_DONE {
        return (Err(FRAME_ENCODING_ERROR), Ghost(wt));
    }
    if !is_frame_permitted(ty, k) {
        return (Err(PROTOCOL_VIOLATION), Ghost(wt));
    }
    let body = slice_subrange(c, n, c.len());
    proof {
        assert(body@ =~= c@.skip(n as int));
    }
    let (x, Ghost(wb)) = parse_frame_body(ty, body, Tracked(bud));
    match x {
        Ok((f, m)) => (Ok((f, n + m)), Ghost(wt + wb)),
        Err(e) => (Err(e), Ghost(wt + wb)),
    }
}

/// A packet payload of kind `k` as a server receives it: its frames, PADDING dropped.
/// Every frame consumes at least one byte, so there are at most `b.len()` of them.
// A run of 1-byte frames (PING) gives one `Frame` per byte, bounded by the datagram size.
pub fn parse_payload(b: &[u8], k: PacketKind, Tracked(bud): Tracked<&mut Budget>) -> (r: (Result<Vec<Frame>, u64>, Ghost<nat>))
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_payload(b@.len()),
        match r.0 {
            Ok(v) => rfc_payload(b@, k) == Ok::<Seq<SpecFrame>, u64>(frames_view(v@))
                && v@.len() <= b@.len() && frames_received(frames_view(v@), k),
            Err(e) => rfc_payload(b@, k) == Err::<Seq<SpecFrame>, u64>(e) && (e
                == FRAME_ENCODING_ERROR || e == PROTOCOL_VIOLATION),
        },
        r.0 matches Err(e) ==> allowed_payload_err(b@, k, e),
        r.1@ <= c_payload(b@.len()),
{
    hide(rfc_frames);
    proof {
        lemma_frames_end(b@, k);
        theorem_payload_received_wf(b@, k);
        theorem_payload_error_codes(b@, k);
    }
    if b.len() == 0 {
        return (Err(PROTOCOL_VIOLATION), Ghost(0));
    }
    // Room for the frames of an ordinary packet; `more_room` moves them once if there are more. Every frame takes at
    // least one byte, so `b.len()` slots always do.
    let mut room: usize = if b.len() < FEW_FRAMES { b.len() } else { FEW_FRAMES };
    let mut out: CapVec<Frame> = CapVec::new(room);
    proof {
        bud.ask(room as nat * byteq::capvec::slot_bytes::<Frame>());
        lemma_frame_slots(room as nat);
    }
    let mut p: usize = 0;
    let ghost mut work: nat = b@.len() + 1;
    proof {
        if let Ok(fs) = rfc_frames(b@, 0, k) {
            assert(frames_view(out@) + fs =~= fs);
        }
    }
    while p < b.len()
        invariant
            bud.n() == old(bud).n(),
            sized() ==> bud.asked() <= old(bud).asked() + m_frame_bufs(p as nat) + (if room == b.len() {
                m_frame_list(b@.len())
            } else {
                88 * FEW_FRAMES as nat
            }),
            p <= b.len(),
            out.wf(),
            out.cap() == room,
            room == b.len() || room == FEW_FRAMES < b.len(),
            out@.len() <= p,
            out@.len() <= room,
            // the list's one move, if the frames passed `FEW_FRAMES`
            work <= b@.len() + 1 + 102 * p + (if room > FEW_FRAMES { c_more_room(FEW_FRAMES as nat, b@.len()) } else { 0 }),
            rfc_frames(b@, 0, k) == prepend(frames_view(out@), rfc_frames(b@, p as int, k)),
            rfc_payload(b@, k) matches Ok(fs) ==> frames_received(fs, k),
            rfc_payload(b@, k) matches Err(e) ==> e == FRAME_ENCODING_ERROR || e
                == PROTOCOL_VIOLATION,
        decreases b.len() - p,
    {
        let (x, Ghost(w)) = next_frame(b, p, k, Tracked(bud));
        proof {
            work = work + w;
        }
        // On an error the list drops: its slots visited and its buffer freed (its frames' buffers are paid at the push).
        let (f, n) = match x {
            Ok(x) => x,
            Err(e) => return (Err(e), Ghost(work + b@.len() + 1)),
        };
        let ghost fv = f@;
        let ghost acc = frames_view(out@);
        match f {
            Frame::Padding => {},
            _ => {
                let (o2, room2, Ghost(wm)) = push_frame(out, room, f, b.len(), Tracked(bud));
                out = o2;
                room = room2;
                proof {
                    work = work + wm;
                }
            },
        }
        proof {
            // the push, and the free of the frame's own buffer (at most its bytes after the type: an ACK's ranges, or one free)
            work = work + 1 + n as nat;
        }
        p = p + n;
        proof {
            if !(fv is Padding) {
                assert(frames_view(out@) =~= acc.push(fv));
                lemma_prepend_push(acc, fv, rfc_frames(b@, p as int, k));
            }
        }
    }
    // `into_vec` cuts the list to its length: its vacant slots visited
    (Ok(out.into_vec()), Ghost(work + b@.len() + 1))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.4
//# The payload of a packet that contains frames MUST contain at least
//# one frame, and MAY contain multiple frames and multiple frame types.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.5
//# CONNECTION_CLOSE
//# frames signaling application errors (type 0x1d) MUST only appear
//# in the application data packet number space.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.5
//# * All other frame types MUST only be sent in the application data
//# packet number space.
/// Writes `frames` back to back as the payload of a packet of kind `k`: at least one frame,
/// each one permitted in that packet type.
// `k` is read only by `requires`, which a plain `cargo build` erases.
#[allow(unused_variables)]
#[verifier::spinoff_prover]
pub fn serialize_payload(frames: &[Frame], k: PacketKind, out: &mut Vec<u8>)
    requires
        frames.len() >= 1,
        frames_sendable(frames_view(frames@), k),
    ensures
        final(out)@ == old(out)@ + spec_frames_bytes(frames_view(frames@)),
{
    let ghost fs = frames_view(frames@);
    let ghost start = out@;
    let mut i: usize = 0;
    proof {
        assert(fs.skip(0) =~= fs);
    }
    while i < frames.len()
        invariant
            i <= frames.len(),
            fs == frames_view(frames@),
            frames_sendable(fs, k),
            start + spec_frames_bytes(fs) == out@ + spec_frames_bytes(fs.skip(i as int)),
        decreases frames.len() - i,
    {
        proof {
            assert(fs.skip(i as int).skip(1) =~= fs.skip(i as int + 1));
            assert(fs.skip(i as int)[0] == fs[i as int]);
            assert(frame_wf(fs[i as int]));
        }
        let ghost before = out@;
        serialize_frame(&frames[i], out);
        proof {
            let fb = spec_frame_bytes(fs[i as int]);
            assert(before + (fb + spec_frames_bytes(fs.skip(i as int + 1))) =~= (before + fb)
                + spec_frames_bytes(fs.skip(i as int + 1)));
        }
        i += 1;
    }
    proof {
        assert(fs.skip(i as int) =~= Seq::<SpecFrame>::empty());
        assert(out@ + Seq::<u8>::empty() =~= out@);
    }
}

} // verus!
