//! The send-side packet codec into buffers reserved up front, on the budget (cat-C15-9b4, AEAD-R3; ruling COST-R2):
//! frames, ACK ranges, the frame list and the long header's head written into a `CapVec<u8>`'s free slots, a tick per
//! byte or per varint (`put_varint_c`'s at most 8), so each costs at most `8` units per byte it writes. Twins of
//! `frame.rs`'s, `ack.rs`'s, `payload.rs`'s and `header.rs`'s `Vec` writers, which the budget-less legacy chain keeps.
use vstd::prelude::*;
use wire::varint::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use h3::frame::put_varint_c;
use crate::ack::*;
use crate::codes::*;
use crate::frame::*;
use crate::header::*;
use crate::payload::*;

verus! {

/// `out` has room for `n` more bytes.
pub open spec fn room(out: CapVec<u8>, n: nat) -> bool {
    out.wf() && out@.len() + n <= out.cap()
}

/// `o1` is `o0` with `x` appended, in the same buffer.
pub open spec fn wrote(o0: CapVec<u8>, o1: CapVec<u8>, x: Seq<u8>) -> bool {
    o1.wf() && o1.cap() == o0.cap() && o1@ == o0@ + x
}

pub proof fn lemma_vlen(v: u64)
    requires
        v <= VARINT_MAX,
    ensures
        1 <= spec_varint(v).len() <= 8,
{
    lemma_serialize_bytes::<true>(v);
}

/// `put_varint_c` at the codec's rate: at most 8 units, so at most 8 per byte written.
pub(crate) fn put_v(v: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        v <= VARINT_MAX,
        room(*old(out), spec_varint(v).len()),
        old(bud).n() >= 8 * spec_varint(v).len(),
    ensures
        wrote(*old(out), *final(out), spec_varint(v)),
        old(bud).n() - final(bud).n() <= 8 * spec_varint(v).len(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_vlen(v);
    }
    put_varint_c(v, out, Tracked(bud));
}

/// `s`, a tick per byte.
pub(crate) fn put_s(s: &[u8], out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        room(*old(out), s@.len()),
        old(bud).n() >= s@.len(),
    ensures
        wrote(*old(out), *final(out), s@),
        old(bud).n() - final(bud).n() == s@.len(),
        final(bud).asked() <= old(bud).asked(),
{
    let _ = out.push_slice_b(s, Tracked(bud));
}

/// One byte, a tick.
pub(crate) fn put_u8(x: u8, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        room(*old(out), 1),
        old(bud).n() >= 1,
    ensures
        wrote(*old(out), *final(out), seq![x]),
        old(bud).n() - final(bud).n() == 1,
        final(bud).asked() <= old(bud).asked(),
{
    tick(Tracked(bud), 1);
    out.push(x);
    assert(out@ =~= old(out)@ + seq![x]);
}

pub(crate) fn put_varints2_c(x: u64, y: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        x <= VARINT_MAX,
        y <= VARINT_MAX,
        room(*old(out), (spec_varint(x) + spec_varint(y)).len()),
        old(bud).n() >= 8 * (spec_varint(x) + spec_varint(y)).len(),
    ensures
        wrote(*old(out), *final(out), spec_varint(x) + spec_varint(y)),
        old(bud).n() - final(bud).n() <= 8 * (spec_varint(x) + spec_varint(y)).len(),
        final(bud).asked() <= old(bud).asked(),
{
    put_v(x, out, Tracked(bud));
    put_v(y, out, Tracked(bud));
    assert(out@ =~= old(out)@ + (spec_varint(x) + spec_varint(y)));
}

fn put_varints3_c(x: u64, y: u64, z: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        x <= VARINT_MAX,
        y <= VARINT_MAX,
        z <= VARINT_MAX,
        room(*old(out), (spec_varint(x) + (spec_varint(y) + spec_varint(z))).len()),
        old(bud).n() >= 8 * (spec_varint(x) + (spec_varint(y) + spec_varint(z))).len(),
    ensures
        wrote(*old(out), *final(out), spec_varint(x) + (spec_varint(y) + spec_varint(z))),
        old(bud).n() - final(bud).n() <= 8 * (spec_varint(x) + (spec_varint(y) + spec_varint(z))).len(),
        final(bud).asked() <= old(bud).asked(),
{
    put_v(x, out, Tracked(bud));
    put_varints2_c(y, z, out, Tracked(bud));
    assert(out@ =~= old(out)@ + (spec_varint(x) + (spec_varint(y) + spec_varint(z))));
}

pub open spec fn opt_v(present: bool, v: u64) -> Seq<u8> {
    if present {
        spec_varint(v)
    } else {
        Seq::empty()
    }
}

fn put_opt_len_bytes_c(present: bool, v: u64, data: &[u8], out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        present ==> v <= VARINT_MAX,
        data.len() <= VARINT_MAX,
        room(*old(out), (opt_v(present, v) + (spec_varint(data.len() as u64) + data@)).len()),
        old(bud).n() >= 8 * (opt_v(present, v) + (spec_varint(data.len() as u64) + data@)).len(),
    ensures
        wrote(*old(out), *final(out), opt_v(present, v) + (spec_varint(data.len() as u64) + data@)),
        old(bud).n() - final(bud).n() <= 8 * (opt_v(present, v) + (spec_varint(data.len() as u64) + data@)).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost start = old(out)@;
    if present {
        put_v(v, out, Tracked(bud));
    }
    put_v(data.len() as u64, out, Tracked(bud));
    put_s(data, out, Tracked(bud));
    assert(out@ =~= start + (opt_v(present, v) + (spec_varint(data.len() as u64) + data@)));
}

fn put_stream_body_c(stream_id: u64, offset: u64, data: &[u8], out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        stream_id <= VARINT_MAX,
        offset + data.len() <= VARINT_MAX,
        room(*old(out), (spec_varint(stream_id) + (opt_v(offset > 0, offset) + (spec_varint(data.len() as u64) + data@))).len()),
        old(bud).n() >= 8 * (spec_varint(stream_id) + (opt_v(offset > 0, offset) + (spec_varint(data.len() as u64)
            + data@))).len(),
    ensures
        wrote(*old(out), *final(out), spec_varint(stream_id) + (opt_v(offset > 0, offset) + (spec_varint(data.len() as u64)
            + data@))),
        old(bud).n() - final(bud).n() <= 8 * (spec_varint(stream_id) + (opt_v(offset > 0, offset) + (spec_varint(
            data.len() as u64,
        ) + data@))).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost start = old(out)@;
    put_v(stream_id, out, Tracked(bud));
    put_opt_len_bytes_c(offset > 0, offset, data, out, Tracked(bud));
    assert(out@ =~= start + (spec_varint(stream_id) + (opt_v(offset > 0, offset) + (spec_varint(data.len() as u64)
        + data@))));
}

fn put_close_body_c(
    app: bool,
    error_code: u64,
    frame_type: u64,
    reason: &[u8],
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        error_code <= VARINT_MAX,
        frame_type <= VARINT_MAX,
        reason.len() <= VARINT_MAX,
        room(*old(out), (spec_varint(error_code) + (opt_v(!app, frame_type) + (spec_varint(reason.len() as u64)
            + reason@))).len()),
        old(bud).n() >= 8 * (spec_varint(error_code) + (opt_v(!app, frame_type) + (spec_varint(reason.len() as u64)
            + reason@))).len(),
    ensures
        wrote(*old(out), *final(out), spec_varint(error_code) + (opt_v(!app, frame_type) + (spec_varint(
            reason.len() as u64,
        ) + reason@))),
        old(bud).n() - final(bud).n() <= 8 * (spec_varint(error_code) + (opt_v(!app, frame_type) + (spec_varint(
            reason.len() as u64,
        ) + reason@))).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost start = old(out)@;
    put_v(error_code, out, Tracked(bud));
    put_opt_len_bytes_c(!app, frame_type, reason, out, Tracked(bud));
    assert(out@ =~= start + (spec_varint(error_code) + (opt_v(!app, frame_type) + (spec_varint(reason.len() as u64)
        + reason@))));
}

pub open spec fn ncid_bytes(seq: u64, retire_prior_to: u64, cid: Seq<u8>, token: Seq<u8>) -> Seq<u8> {
    spec_varint(seq) + (spec_varint(retire_prior_to) + (seq![cid.len() as u8] + (cid + token)))
}

fn put_ncid_body_c(
    seq: u64,
    retire_prior_to: u64,
    cid: &[u8],
    token: &[u8],
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        seq <= VARINT_MAX,
        retire_prior_to <= VARINT_MAX,
        room(*old(out), ncid_bytes(seq, retire_prior_to, cid@, token@).len()),
        old(bud).n() >= 8 * ncid_bytes(seq, retire_prior_to, cid@, token@).len(),
    ensures
        wrote(*old(out), *final(out), ncid_bytes(seq, retire_prior_to, cid@, token@)),
        old(bud).n() - final(bud).n() <= 8 * ncid_bytes(seq, retire_prior_to, cid@, token@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost start = old(out)@;
    put_varints2_c(seq, retire_prior_to, out, Tracked(bud));
    put_u8(cid.len() as u8, out, Tracked(bud));
    put_s(cid, out, Tracked(bud));
    put_s(token, out, Tracked(bud));
    assert(out@ =~= start + ncid_bytes(seq, retire_prior_to, cid@, token@));
}

/// `serialize_body_a` into `out`'s free slots.
#[verifier::spinoff_prover]
fn serialize_body_a_c(f: &Frame, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        frame_wf(f@),
        f is ResetStream || f is StopSending || f is Crypto || f is Stream || f is MaxData || f is MaxStreamData
            || f is MaxStreams || f is DataBlocked,
        room(*old(out), spec_frame_body(f@).len()),
        old(bud).n() >= 8 * spec_frame_body(f@).len(),
    ensures
        wrote(*old(out), *final(out), spec_frame_body(f@)),
        old(bud).n() - final(bud).n() <= 8 * spec_frame_body(f@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_streams_limit();
    }
    match f {
        Frame::ResetStream { stream_id, error_code, final_size } => put_varints3_c(
            *stream_id,
            *error_code,
            *final_size,
            out,
            Tracked(bud),
        ),
        Frame::StopSending { stream_id, error_code } => put_varints2_c(*stream_id, *error_code, out, Tracked(bud)),
        Frame::Crypto { offset, data } => put_opt_len_bytes_c(true, *offset, data.as_slice(), out, Tracked(bud)),
        Frame::Stream { stream_id, offset, data, .. } => put_stream_body_c(
            *stream_id,
            *offset,
            data.as_slice(),
            out,
            Tracked(bud),
        ),
        Frame::MaxData(v) => put_v(*v, out, Tracked(bud)),
        Frame::MaxStreamData { stream_id, max } => put_varints2_c(*stream_id, *max, out, Tracked(bud)),
        Frame::MaxStreams { max, .. } => put_v(*max, out, Tracked(bud)),
        Frame::DataBlocked(v) => put_v(*v, out, Tracked(bud)),
        _ => {
            assert(false);
        },
    }
}

/// `serialize_body_b` into `out`'s free slots.
#[verifier::spinoff_prover]
fn serialize_body_b_c(f: &Frame, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        frame_wf(f@),
        !(f is Ack),
        !(f is ResetStream || f is StopSending || f is Crypto || f is Stream || f is MaxData || f is MaxStreamData
            || f is MaxStreams || f is DataBlocked),
        room(*old(out), spec_frame_body(f@).len()),
        old(bud).n() >= 8 * spec_frame_body(f@).len(),
    ensures
        wrote(*old(out), *final(out), spec_frame_body(f@)),
        old(bud).n() - final(bud).n() <= 8 * spec_frame_body(f@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_streams_limit();
    }
    match f {
        Frame::StreamDataBlocked { stream_id, max } => put_varints2_c(*stream_id, *max, out, Tracked(bud)),
        Frame::StreamsBlocked { max, .. } => put_v(*max, out, Tracked(bud)),
        Frame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => put_ncid_body_c(
            *seq,
            *retire_prior_to,
            cid.as_slice(),
            reset_token.as_slice(),
            out,
            Tracked(bud),
        ),
        Frame::RetireConnectionId(v) => put_v(*v, out, Tracked(bud)),
        Frame::PathChallenge(d) => put_s(d.as_slice(), out, Tracked(bud)),
        Frame::PathResponse(d) => put_s(d.as_slice(), out, Tracked(bud)),
        Frame::ConnectionClose { app, error_code, frame_type, reason } => put_close_body_c(
            *app,
            *error_code,
            *frame_type,
            reason.as_slice(),
            out,
            Tracked(bud),
        ),
        _ => {
            assert(old(out)@ + Seq::<u8>::empty() =~= old(out)@);
        },
    }
}

/// The (Gap, ACK Range Length) pairs into `out`'s free slots.
fn put_ranges_c(r: &AckRanges, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0 <= VARINT_MAX && r@[i].1 <= VARINT_MAX,
        room(*old(out), spec_pairs_bytes(r@).len()),
        old(bud).n() >= 8 * spec_pairs_bytes(r@).len(),
    ensures
        wrote(*old(out), *final(out), spec_pairs_bytes(r@)),
        old(bud).n() - final(bud).n() <= 8 * spec_pairs_bytes(r@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost head = out@;
    let ghost n0 = bud.n();
    let ghost cap = out.cap();
    let mut i: usize = 0;
    proof {
        assert(r@.take(0) =~= Seq::<(u64, u64)>::empty());
        assert(head + Seq::<u8>::empty() =~= head);
    }
    while i < r.len()
        invariant
            bud.asked() <= old(bud).asked(),
            i <= r@.len(),
            forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).0 <= VARINT_MAX && r@[j].1 <= VARINT_MAX,
            out.wf(),
            out.cap() == cap,
            head.len() + spec_pairs_bytes(r@).len() <= cap,
            n0 >= 8 * spec_pairs_bytes(r@).len(),
            out@ == head + spec_pairs_bytes(r@.take(i as int)),
            n0 - bud.n() <= 8 * spec_pairs_bytes(r@.take(i as int)).len(),
        decreases r@.len() - i,
    {
        let (gap, len) = r.index(i);
        proof {
            assert(r@.take(i + 1) =~= r@.take(i as int).push(r@[i as int]));
            lemma_pairs_bytes_snoc(r@.take(i as int), r@[i as int]);
            lemma_pairs_split(r@, i + 1);
        }
        let ghost before = out@;
        put_v(gap, out, Tracked(bud));
        put_v(len, out, Tracked(bud));
        proof {
            assert(before + spec_varint(gap) + spec_varint(len) =~= before + spec_pair_bytes((gap, len)));
            assert(head + spec_pairs_bytes(r@.take(i as int)) + spec_pair_bytes((gap, len)) =~= head + (
            spec_pairs_bytes(r@.take(i as int)) + spec_pair_bytes((gap, len))));
        }
        i = i + 1;
    }
    proof {
        assert(r@.take(r@.len() as int) =~= r@);
    }
}

/// `spec_pairs_bytes` splits at `i`.
proof fn lemma_pairs_split(r: Seq<(u64, u64)>, i: int)
    requires
        0 <= i <= r.len(),
    ensures
        spec_pairs_bytes(r.take(i)) + spec_pairs_bytes(r.skip(i)) == spec_pairs_bytes(r),
    decreases i,
{
    if i == 0 {
        assert(r.take(0) =~= Seq::<(u64, u64)>::empty());
        assert(r.skip(0) =~= r);
        assert(Seq::<u8>::empty() + spec_pairs_bytes(r) =~= spec_pairs_bytes(r));
    } else {
        let t = r.skip(1);
        lemma_pairs_split(t, i - 1);
        assert(r.take(i) =~= seq![r[0]] + t.take(i - 1));
        assert(r.skip(i) =~= t.skip(i - 1));
        assert(r =~= seq![r[0]] + t);
        lemma_pairs_cons(r[0], t.take(i - 1));
        lemma_pairs_cons(r[0], t);
        assert((spec_pair_bytes(r[0]) + spec_pairs_bytes(t.take(i - 1))) + spec_pairs_bytes(t.skip(i - 1)) =~= spec_pair_bytes(r[0])
            + (spec_pairs_bytes(t.take(i - 1)) + spec_pairs_bytes(t.skip(i - 1))));
    }
}

/// `spec_pairs_bytes` of a sequence with `x` in front.
proof fn lemma_pairs_cons(x: (u64, u64), s: Seq<(u64, u64)>)
    ensures
        spec_pairs_bytes(seq![x] + s) == spec_pair_bytes(x) + spec_pairs_bytes(s),
{
    let c = seq![x] + s;
    assert(c[0] == x);
    assert(c.skip(1) =~= s);
}

/// An ACK frame's type and the four varints before its ranges.
pub open spec fn ack_head(ty: u64, a: SpecAck) -> Seq<u8> {
    spec_varint(ty) + ((spec_varint(a.largest) + spec_varint(a.delay)) + (spec_varint(a.ranges.len() as u64)
        + spec_varint(a.first_range)))
}

fn put_ack_head_c(ty: u64, a: &AckFrame, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        ty <= VARINT_MAX,
        ack_encodable(a@),
        room(*old(out), ack_head(ty, a@).len()),
        old(bud).n() >= 8 * ack_head(ty, a@).len(),
    ensures
        wrote(*old(out), *final(out), ack_head(ty, a@)),
        old(bud).n() - final(bud).n() <= 8 * ack_head(ty, a@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    hide(ack_encodable);
    hide(spec_varint);
    proof {
        reveal(ack_encodable);
        assert(a.largest <= VARINT_MAX && a.delay <= VARINT_MAX && a.first_range <= VARINT_MAX && a.ranges@.len()
            <= VARINT_MAX);
    }
    let ghost x0 = old(out)@;
    let n = a.ranges.len() as u64;
    put_v(ty, out, Tracked(bud));
    put_varints2_c(a.largest, a.delay, out, Tracked(bud));
    put_varints2_c(n, a.first_range, out, Tracked(bud));
    assert(out@ =~= x0 + ack_head(ty, a@));
}

fn put_ecn_c(ecn: Option<(u64, u64, u64)>, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        ecn matches Some((e0, e1, ce)) ==> e0 <= VARINT_MAX && e1 <= VARINT_MAX && ce <= VARINT_MAX,
        room(*old(out), spec_ecn_bytes(ecn).len()),
        old(bud).n() >= 8 * spec_ecn_bytes(ecn).len(),
    ensures
        wrote(*old(out), *final(out), spec_ecn_bytes(ecn)),
        old(bud).n() - final(bud).n() <= 8 * spec_ecn_bytes(ecn).len(),
        final(bud).asked() <= old(bud).asked(),
{
    match ecn {
        Some((e0, e1, ce)) => {
            put_v(e0, out, Tracked(bud));
            put_v(e1, out, Tracked(bud));
            put_v(ce, out, Tracked(bud));
        },
        None => {},
    }
    assert(out@ =~= old(out)@ + spec_ecn_bytes(ecn));
}

/// The ACK frame as its head, its ranges and its ECN counts.
proof fn lemma_ack_split(a: SpecAck)
    ensures
        spec_ack_bytes(a) == ack_head(spec_ack_type(a), a) + (spec_pairs_bytes(a.ranges) + spec_ecn_bytes(a.ecn)),
{
    lemma_assoc6(
        spec_varint(spec_ack_type(a)),
        spec_varint(a.largest),
        spec_varint(a.delay),
        spec_varint(a.ranges.len() as u64),
        spec_varint(a.first_range),
        spec_pairs_bytes(a.ranges) + spec_ecn_bytes(a.ecn),
    );
}

/// The right-nested six-way concatenation of `spec_ack_bytes` regrouped as `ack_head`'s shape plus the rest.
proof fn lemma_assoc6(t: Seq<u8>, l: Seq<u8>, d: Seq<u8>, c: Seq<u8>, f: Seq<u8>, r: Seq<u8>)
    ensures
        t + (l + (d + (c + (f + r)))) == (t + ((l + d) + (c + f))) + r,
{
    assert(t + (l + (d + (c + (f + r)))) =~= (t + ((l + d) + (c + f))) + r);
}

proof fn lemma_cat3(x: Seq<u8>, h: Seq<u8>, p: Seq<u8>, e: Seq<u8>)
    ensures
        ((x + h) + p) + e == x + (h + (p + e)),
{
    assert(((x + h) + p) + e =~= x + (h + (p + e)));
}

/// `serialize_ack` into `out`'s free slots.
pub fn serialize_ack_c(a: &AckFrame, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        ack_encodable(a@),
        room(*old(out), spec_ack_bytes(a@).len()),
        old(bud).n() >= 8 * spec_ack_bytes(a@).len(),
    ensures
        wrote(*old(out), *final(out), spec_ack_bytes(a@)),
        old(bud).n() - final(bud).n() <= 8 * spec_ack_bytes(a@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    hide(spec_ack_bytes);
    hide(ack_head);
    hide(spec_pairs_bytes);
    hide(spec_ecn_bytes);
    let ty = match a.ecn {
        Some(_) => FRAME_ACK_ECN,
        None => FRAME_ACK,
    };
    let ghost x0 = old(out)@;
    let ghost hd = ack_head(ty, a@);
    let ghost pr = spec_pairs_bytes(a.ranges@);
    let ghost e = spec_ecn_bytes(a.ecn);
    proof {
        lemma_ack_split(a@);
        assert(ty == spec_ack_type(a@));
        lemma_cat3(x0, hd, pr, e);
    }
    put_ack_head_c(ty, a, out, Tracked(bud));
    put_ranges_c(&a.ranges, out, Tracked(bud));
    put_ecn_c(a.ecn, out, Tracked(bud));
}

/// `serialize_frame` into `out`'s free slots: at most 8 units per byte.
pub fn serialize_frame_c(f: &Frame, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        frame_wf(f@),
        room(*old(out), spec_frame_bytes(f@).len()),
        old(bud).n() >= 8 * spec_frame_bytes(f@).len(),
    ensures
        wrote(*old(out), *final(out), spec_frame_bytes(f@)),
        old(bud).n() - final(bud).n() <= 8 * spec_frame_bytes(f@).len(),
        final(bud).asked() <= old(bud).asked(),
{
    if let Frame::Ack(a) = f {
        serialize_ack_c(a, out, Tracked(bud));
        return;
    }
    let ghost start = old(out)@;
    proof {
        lemma_frame_type_small(f@);
    }
    put_v(frame_type_of(f), out, Tracked(bud));
    match f {
        Frame::ResetStream { .. }
        | Frame::StopSending { .. }
        | Frame::Crypto { .. }
        | Frame::Stream { .. }
        | Frame::MaxData(_)
        | Frame::MaxStreamData { .. }
        | Frame::MaxStreams { .. }
        | Frame::DataBlocked(_) => serialize_body_a_c(f, out, Tracked(bud)),
        _ => serialize_body_b_c(f, out, Tracked(bud)),
    }
    assert(out@ =~= start + spec_frame_bytes(f@));
}

/// `serialize_payload_c`'s loop before frame `i`: the frame is well formed and its bytes are the next of the payload
/// (`full`), of which `out` holds the part before it.
proof fn lemma_payload_at(fs: Seq<SpecFrame>, i: int, k: PacketKind, full: Seq<u8>, out: Seq<u8>)
    requires
        0 <= i < fs.len(),
        frames_sendable(fs, k),
        full == out + spec_frames_bytes(fs.skip(i)),
    ensures
        frame_wf(fs[i]),
        full.len() == out.len() + spec_frames_bytes(fs.skip(i)).len(),
        spec_frames_bytes(fs.skip(i)) == spec_frame_bytes(fs[i]) + spec_frames_bytes(fs.skip(i + 1)),
{
    assert(fs.skip(i).skip(1) =~= fs.skip(i + 1));
    assert(fs.skip(i)[0] == fs[i]);
}

/// ... and after it.
proof fn lemma_payload_put(fs: Seq<SpecFrame>, i: int, full: Seq<u8>, before: Seq<u8>, out: Seq<u8>)
    requires
        0 <= i < fs.len(),
        full == before + spec_frames_bytes(fs.skip(i)),
        spec_frames_bytes(fs.skip(i)) == spec_frame_bytes(fs[i]) + spec_frames_bytes(fs.skip(i + 1)),
        out == before + spec_frame_bytes(fs[i]),
    ensures
        full == out + spec_frames_bytes(fs.skip(i + 1)),
{
    let fb = spec_frame_bytes(fs[i]);
    assert(before + (fb + spec_frames_bytes(fs.skip(i + 1))) =~= (before + fb) + spec_frames_bytes(fs.skip(i + 1)));
}

/// `serialize_payload` into `out`'s free slots: at most 8 units per byte.
pub fn serialize_payload_c(frames: &[Frame], k: PacketKind, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        frames.len() >= 1,
        frames_sendable(frames_view(frames@), k),
        room(*old(out), spec_frames_bytes(frames_view(frames@)).len()),
        old(bud).n() >= 8 * spec_frames_bytes(frames_view(frames@)).len(),
    ensures
        wrote(*old(out), *final(out), spec_frames_bytes(frames_view(frames@))),
        old(bud).n() - final(bud).n() <= 8 * spec_frames_bytes(frames_view(frames@)).len(),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost fs = frames_view(frames@);
    let ghost start = out@;
    let ghost all = spec_frames_bytes(fs);
    let ghost n0 = bud.n();
    let ghost cap = out.cap();
    let mut i: usize = 0;
    proof {
        assert(fs.skip(0) =~= fs);
    }
    while i < frames.len()
        invariant
            bud.asked() <= old(bud).asked(),
            i <= frames.len(),
            fs == frames_view(frames@),
            frames_sendable(fs, k),
            all == spec_frames_bytes(fs),
            out.wf(),
            out.cap() == cap,
            start.len() + all.len() <= cap,
            n0 >= 8 * all.len(),
            start + all == out@ + spec_frames_bytes(fs.skip(i as int)),
            n0 - bud.n() <= 8 * (out@.len() - start.len()),
        decreases frames.len() - i,
    {
        proof {
            lemma_payload_at(fs, i as int, k, start + all, out@);
        }
        let ghost before = out@;
        serialize_frame_c(&frames[i], out, Tracked(bud));
        proof {
            lemma_payload_put(fs, i as int, start + all, before, out@);
        }
        i += 1;
    }
    proof {
        assert(fs.skip(i as int) =~= Seq::<SpecFrame>::empty());
        assert(out@ + Seq::<u8>::empty() =~= out@);
    }
}

/// `put_long_head` into `out`'s free slots: the first byte, Version and both CIDs with their lengths.
#[verifier::spinoff_prover]
pub fn put_long_head_c(
    ty: LongType,
    dcid: &[u8],
    scid: &[u8],
    pn_len: u8,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        ty != LongType::ZeroRtt,
        dcid.len() <= MAX_CID_LEN,
        scid.len() <= MAX_CID_LEN,
        1 <= pn_len <= 4,
        room(*old(out), spec_long_head(ty, dcid@, scid@, pn_len).len()),
        old(bud).n() >= spec_long_head(ty, dcid@, scid@, pn_len).len(),
    ensures
        wrote(*old(out), *final(out), spec_long_head(ty, dcid@, scid@, pn_len)),
        old(bud).n() - final(bud).n() == spec_long_head(ty, dcid@, scid@, pn_len).len(),
        spec_long_head(ty, dcid@, scid@, pn_len).len() == 7 + dcid.len() + scid.len(),
        final(bud).asked() <= old(bud).asked(),
{
    let code: u8 = match ty {
        LongType::Initial => 0,
        LongType::ZeroRtt => 1,
        LongType::Handshake => 2,
    };
    proof {
        bv_long_first_byte(code, (pn_len - 1) as u8);
    }
    let ghost h = spec_long_head(ty, dcid@, scid@, pn_len);
    assert(h.len() == 7 + dcid.len() + scid.len());
    put_u8(0xc0u8 | (code << 4u8) | (pn_len - 1), out, Tracked(bud));
    put_u8((QUIC_V1 >> 24u32) as u8, out, Tracked(bud));
    put_u8((QUIC_V1 >> 16u32) as u8, out, Tracked(bud));
    put_u8((QUIC_V1 >> 8u32) as u8, out, Tracked(bud));
    put_u8(QUIC_V1 as u8, out, Tracked(bud));
    put_u8(dcid.len() as u8, out, Tracked(bud));
    put_s(dcid, out, Tracked(bud));
    put_u8(scid.len() as u8, out, Tracked(bud));
    put_s(scid, out, Tracked(bud));
    assert(out@ =~= old(out)@ + h);
}

} // verus!
