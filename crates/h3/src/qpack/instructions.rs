//! QPACK encoder- and decoder-stream instructions at dynamic table capacity 0 (RFC 9204
//! §4.3, §4.4): RFC-derived specs, executable stream scanners, and proofs that the two agree.
//!
//! We advertise SETTINGS_QPACK_MAX_TABLE_CAPACITY = 0 and never send dynamic references, so
//! the only valid peer instructions are Set Dynamic Table Capacity 0 (encoder stream) and
//! Stream Cancellation (decoder stream). Our own encoder side is silent by construction: this
//! crate has no encoder-instruction serializer.

// Used only in ghost code, which a plain `cargo build` erases.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[allow(unused_imports)]
use byteq::budget::{tick, Budget};
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use crate::codes::*;
use crate::qpack::int::*;
// Ghost only: the peer's uni stream these scanners run on.
#[allow(unused_imports)]
use crate::uni::SeenUni;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::uni::{rfc_uni_stream, type_then};
#[cfg(verus_keep_ghost)]
use crate::uni_tok::allowed_uni_err;

verus! {

/// `Ok(n)`: `b[..n]` is a sequence of complete valid instructions and `b[n..]` is a strict
/// prefix of one instruction (or empty). `Err(code)`: the stream is a connection error.
pub open spec fn add_ok(r: Result<nat, u64>, n: nat) -> Result<nat, u64> {
    match r {
        Ok(m) => Ok(m + n),
        Err(c) => Err(c),
    }
}

pub open spec fn result_view(r: Result<usize, u64>) -> Result<nat, u64> {
    match r {
        Ok(n) => Ok(n as nat),
        Err(c) => Err(c),
    }
}

// =============================================================================
// Lemmas
// =============================================================================

proof fn lemma_add_ok_zero(r: Result<nat, u64>)
    ensures
        add_ok(r, 0) == r,
{
}

proof fn lemma_skip_skip(b: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= b.len(),
        0 <= j <= b.len() - i,
    ensures
        b.skip(i).skip(j) == b.skip(i + j),
{
    assert(b.skip(i).skip(j) =~= b.skip(i + j));
}

// =============================================================================
// Encoder stream (RFC 9204 §4.3)
// =============================================================================

#[verifier::decreases_by]
proof fn encoder_stream_decreases(b: Seq<u8>) {
    lemma_prefix_int_consumed(5, b);
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.3.1
//# The decoder MUST treat a new dynamic table capacity
//# value that exceeds this limit as a connection error of type
//# QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.2
//# It is an error if the encoder attempts to add an
//# entry that is larger than the dynamic table capacity; the decoder
//# MUST treat this as a connection error of type
//# QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.2.3
//# If the decoder encounters a reference in an encoder instruction to a
//# dynamic table entry that has already been evicted, it MUST treat this
//# as a connection error of type QPACK_ENCODER_STREAM_ERROR.
/// Capacity is 0 (the limit we advertised), so: Insert With Name Reference (`1…`) and Insert
/// With Literal Name (`01…`) are always oversized, Duplicate (`000…`) always references an
/// evicted (nonexistent) entry, and Set Dynamic Table Capacity (`001…`) is valid only with
/// value 0. Insert and Duplicate are errors from their first byte.
pub open spec fn rfc_encoder_stream(b: Seq<u8>) -> Result<nat, u64>
    decreases b.len(),
    via encoder_stream_decreases
{
    if b.len() == 0 {
        Ok(0)
    } else if b[0] & 0xE0u8 != 0x20u8 {
        Err(QPACK_ENCODER_STREAM_ERROR)
    } else {
        match rfc_prefix_int(5, b) {
            PrefixIntSpec::Incomplete => Ok(0),
            PrefixIntSpec::TooLarge => Err(QPACK_ENCODER_STREAM_ERROR),
            PrefixIntSpec::Value { value, consumed } => if value > 0 {
                Err(QPACK_ENCODER_STREAM_ERROR)
            } else {
                add_ok(rfc_encoder_stream(b.skip(consumed as int)), consumed)
            },
        }
    }
}

/// The cost constant of `process_encoder_stream` and `process_decoder_stream`: per instruction (at least one byte), a
/// prefix integer (at most 11) and the step.
#[verifier::inline]
pub open spec fn c_instr() -> nat {
    13
}

/// The error of the instructions `b` is the whole stream's, on the peer's first encoder or decoder stream.
proof fn lemma_qpack_allowed(b: Seq<u8>)
    ensures
        forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_ENCODER, b) && !seen.encoder ==> (rfc_encoder_stream(b) matches Err(c)
                ==> (#[trigger] rfc_uni_stream(all, f, seen)).1 == Some(c)),
        forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_DECODER, b) && !seen.decoder ==> (rfc_decoder_stream(b) matches Err(c)
                ==> (#[trigger] rfc_uni_stream(all, f, seen)).1 == Some(c)),
{
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-3.1
//# If this index is received on the encoder stream, this MUST be treated as a connection error of type
//# QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-7.4
//# If an implementation encounters a value larger than it is able to decode, this MUST be treated as a stream error
//# of type QPACK_DECOMPRESSION_FAILED if on a request stream or a connection error of the appropriate type if on
//# the encoder or decoder stream.
/// Scans the peer's encoder-stream bytes; see `rfc_encoder_stream`.
pub fn process_encoder_stream(buf: &[u8]) -> (r: (Result<usize, u64>, Ghost<nat>))
    ensures
        result_view(r.0) == rfc_encoder_stream(buf@),
        // RFC 9114 §6.2.1, RFC 9204 §4.2: on the peer's encoder stream these bytes earn the stream that error.
        r.0 matches Err(e) ==> forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_ENCODER, buf@) && !seen.encoder ==> #[trigger] allowed_uni_err(all, f, seen, e),
        r.1@ <= c_instr() * (buf@.len() + 1),
{
    let mut pos: usize = 0;
    let ghost mut work: nat = 1;
    proof {
        assert(buf@.skip(0) =~= buf@);
        lemma_add_ok_zero(rfc_encoder_stream(buf@));
        lemma_qpack_allowed(buf@);
    }
    while pos < buf.len()
        invariant
            pos <= buf.len(),
            work <= 12 * pos + 1,
            rfc_encoder_stream(buf@) == add_ok(rfc_encoder_stream(buf@.skip(pos as int)), pos as nat),
        decreases buf.len() - pos,
    {
        let ghost w_it: nat = work;
        proof {
            // this iteration's unit and, below, its parse's cost, each charged before the exits after it
            // (sc-budget-unticked)
            work = work + 1;
        }
        if buf[pos] & 0xE0 != 0x20 {
            proof {
                // the iteration's charges are in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid(w_it, 1, work);
            }
            return (Err(QPACK_ENCODER_STREAM_ERROR), Ghost(work));
        }
        let rest = slice_subrange(buf, pos, buf.len());
        proof {
            assert(rest@ =~= buf@.skip(pos as int));
            lemma_prefix_int_consumed(5, rest@);
        }
        let (pi, Ghost(cp)) = parse_prefix_int(5, rest);
        proof {
            work = work + cp;
        }
        match pi {
            PrefixInt::Incomplete => {
                proof {
                    // the iteration's charges are in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid(w_it, 1 + cp, work);
                }
                return (Ok(pos), Ghost(work));
            },
            PrefixInt::TooLarge => {
                proof {
                    // the iteration's charges are in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid(w_it, 1 + cp, work);
                }
                return (Err(QPACK_ENCODER_STREAM_ERROR), Ghost(work));
            },
            PrefixInt::Value { value, consumed } => {
                if value > 0 {
                    proof {
                        // the iteration's charges are in what the exit returns (sc-budget-unticked)
                        crate::frame::lemma_paid(w_it, 1 + cp, work);
                    }
                    return (Err(QPACK_ENCODER_STREAM_ERROR), Ghost(work));
                }
                proof {
                    lemma_skip_skip(buf@, pos as int, consumed as int);
                }
                pos += consumed;
            },
        }
    }
    proof {
        assert(buf@.skip(pos as int).len() == 0);
    }
    (Ok(pos), Ghost(work))
}

/// `process_encoder_stream` on the Budget API (FD-7).
pub fn process_encoder_stream_b(buf: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, u64>)
    requires
        old(bud).n() >= c_instr() * (buf@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        result_view(r) == rfc_encoder_stream(buf@),
        // RFC 9114 §6.2.1, RFC 9204 §4.2: on the peer's encoder stream these bytes earn the stream that error.
        r matches Err(e) ==> forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_ENCODER, buf@) && !seen.encoder ==> #[trigger] allowed_uni_err(all, f, seen, e),
        old(bud).n() - final(bud).n() <= c_instr() * (buf@.len() + 1),
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut pos: usize = 0;
    proof {
        assert(buf@.skip(0) =~= buf@);
        lemma_add_ok_zero(rfc_encoder_stream(buf@));
        lemma_qpack_allowed(buf@);
    }
    while pos < buf.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            pos <= buf.len(),
            b0 == old(bud).n(),
            b0 >= c_instr() * (buf@.len() + 1),
            b0 - bud.n() <= 12 * pos + 1,
            rfc_encoder_stream(buf@) == add_ok(rfc_encoder_stream(buf@.skip(pos as int)), pos as nat),
        decreases buf.len() - pos,
    {
        tick(Tracked(bud), 1);
        if buf[pos] & 0xE0 != 0x20 {
            return Err(QPACK_ENCODER_STREAM_ERROR);
        }
        let rest = slice_subrange(buf, pos, buf.len());
        proof {
            assert(rest@ =~= buf@.skip(pos as int));
            lemma_prefix_int_consumed(5, rest@);
        }
        let pi = parse_prefix_int_w_b(5, rest, Tracked(bud));
        match pi {
            PrefixInt::Incomplete => {
                return Ok(pos);
            },
            PrefixInt::TooLarge => {
                return Err(QPACK_ENCODER_STREAM_ERROR);
            },
            PrefixInt::Value { value, consumed } => {
                if value > 0 {
                    return Err(QPACK_ENCODER_STREAM_ERROR);
                }
                proof {
                    lemma_skip_skip(buf@, pos as int, consumed as int);
                }
                pos += consumed;
            },
        }
    }
    proof {
        assert(buf@.skip(pos as int).len() == 0);
    }
    Ok(pos)
}

/// Split: once `b` scans to `Ok(n)`, bytes appended after it are scanned as if the first `n`
/// (complete instructions) were gone.
pub proof fn lemma_encoder_stream_split(b: Seq<u8>, t: Seq<u8>)
    requires
        rfc_encoder_stream(b) is Ok,
    ensures
        ({
            let n = rfc_encoder_stream(b)->Ok_0;
            &&& n <= b.len()
            &&& b.len() - n <= 1 + PREFIX_INT_MAX_CONT
            &&& rfc_encoder_stream(b + t) == add_ok(rfc_encoder_stream(b.skip(n as int) + t), n)
        }),
    decreases b.len(),
{
    hide(rfc_prefix_int);
    assert(b.skip(0) =~= b);
    if b.len() > 0 && b[0] & 0xE0u8 == 0x20u8 {
        assert((b + t)[0] == b[0]);
        lemma_prefix_int_consumed(5, b);
        if rfc_prefix_int(5, b) is Incomplete {
            lemma_prefix_int_incomplete_len(5, b);
        }
        if let PrefixIntSpec::Value { value: _, consumed: c } = rfc_prefix_int(5, b) {
            lemma_prefix_int_append(5, b, t);
            let s = b.skip(c as int);
            lemma_encoder_stream_split(s, t);
            let m = rfc_encoder_stream(s)->Ok_0;
            assert((b + t).skip(c as int) =~= s + t);
            lemma_skip_skip(b, c as int, m as int);
        }
    } else if b.len() == 0 {
        assert(b + t =~= t);
    }
}

// =============================================================================
// Decoder stream (RFC 9204 §4.4)
// =============================================================================

#[verifier::decreases_by]
proof fn decoder_stream_decreases(b: Seq<u8>) {
    lemma_prefix_int_consumed(6, b);
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.4.1
//# If an encoder receives a Section Acknowledgment instruction referring
//# to a stream on which every encoded field section with a non-zero
//# Required Insert Count has already been acknowledged, this MUST be
//# treated as a connection error of type QPACK_DECODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.4.3
//# An encoder that receives an Increment field equal to zero, or one
//# that increases the Known Received Count beyond what the encoder has
//# sent, MUST treat this as a connection error of type
//# QPACK_DECODER_STREAM_ERROR.
/// We emit no dynamic references and no insertions, so Section Acknowledgment (`1…`) has no
/// stream to acknowledge and Insert Count Increment (`00…`) always exceeds the 0 we sent;
/// both are errors from their first byte. Stream Cancellation (`01…`, 6-bit stream ID) is
/// valid once complete.
pub open spec fn rfc_decoder_stream(b: Seq<u8>) -> Result<nat, u64>
    decreases b.len(),
    via decoder_stream_decreases
{
    if b.len() == 0 {
        Ok(0)
    } else if b[0] & 0xC0u8 != 0x40u8 {
        Err(QPACK_DECODER_STREAM_ERROR)
    } else {
        match rfc_prefix_int(6, b) {
            PrefixIntSpec::Incomplete => Ok(0),
            PrefixIntSpec::TooLarge => Err(QPACK_DECODER_STREAM_ERROR),
            PrefixIntSpec::Value { value, consumed } => add_ok(
                rfc_decoder_stream(b.skip(consumed as int)),
                consumed,
            ),
        }
    }
}

/// Scans the peer's decoder-stream bytes; see `rfc_decoder_stream`.
pub fn process_decoder_stream(buf: &[u8]) -> (r: (Result<usize, u64>, Ghost<nat>))
    ensures
        result_view(r.0) == rfc_decoder_stream(buf@),
        // RFC 9114 §6.2.1, RFC 9204 §4.2: on the peer's decoder stream these bytes earn the stream that error.
        r.0 matches Err(e) ==> forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_DECODER, buf@) && !seen.decoder ==> #[trigger] allowed_uni_err(all, f, seen, e),
        r.1@ <= c_instr() * (buf@.len() + 1),
{
    let mut pos: usize = 0;
    let ghost mut work: nat = 1;
    proof {
        assert(buf@.skip(0) =~= buf@);
        lemma_add_ok_zero(rfc_decoder_stream(buf@));
        lemma_qpack_allowed(buf@);
    }
    while pos < buf.len()
        invariant
            pos <= buf.len(),
            work <= 12 * pos + 1,
            rfc_decoder_stream(buf@) == add_ok(rfc_decoder_stream(buf@.skip(pos as int)), pos as nat),
        decreases buf.len() - pos,
    {
        let ghost w_it: nat = work;
        proof {
            // this iteration's unit and, below, its parse's cost, each charged before the exits after it
            // (sc-budget-unticked)
            work = work + 1;
        }
        if buf[pos] & 0xC0 != 0x40 {
            proof {
                // the iteration's charges are in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid(w_it, 1, work);
            }
            return (Err(QPACK_DECODER_STREAM_ERROR), Ghost(work));
        }
        let rest = slice_subrange(buf, pos, buf.len());
        proof {
            assert(rest@ =~= buf@.skip(pos as int));
            lemma_prefix_int_consumed(6, rest@);
        }
        let (pi, Ghost(cp)) = parse_prefix_int(6, rest);
        proof {
            work = work + cp;
        }
        match pi {
            PrefixInt::Incomplete => {
                proof {
                    // the iteration's charges are in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid(w_it, 1 + cp, work);
                }
                return (Ok(pos), Ghost(work));
            },
            PrefixInt::TooLarge => {
                proof {
                    // the iteration's charges are in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid(w_it, 1 + cp, work);
                }
                return (Err(QPACK_DECODER_STREAM_ERROR), Ghost(work));
            },
            PrefixInt::Value { value: _, consumed } => {
                proof {
                    lemma_skip_skip(buf@, pos as int, consumed as int);
                }
                pos += consumed;
            },
        }
    }
    proof {
        assert(buf@.skip(pos as int).len() == 0);
    }
    (Ok(pos), Ghost(work))
}

/// `process_decoder_stream` on the Budget API (FD-7).
pub fn process_decoder_stream_b(buf: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, u64>)
    requires
        old(bud).n() >= c_instr() * (buf@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        result_view(r) == rfc_decoder_stream(buf@),
        // RFC 9114 §6.2.1, RFC 9204 §4.2: on the peer's decoder stream these bytes earn the stream that error.
        r matches Err(e) ==> forall|all: Seq<u8>, f: bool, seen: SeenUni|
            type_then(all, STREAM_QPACK_DECODER, buf@) && !seen.decoder ==> #[trigger] allowed_uni_err(all, f, seen, e),
        old(bud).n() - final(bud).n() <= c_instr() * (buf@.len() + 1),
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut pos: usize = 0;
    proof {
        assert(buf@.skip(0) =~= buf@);
        lemma_add_ok_zero(rfc_decoder_stream(buf@));
        lemma_qpack_allowed(buf@);
    }
    while pos < buf.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            pos <= buf.len(),
            b0 == old(bud).n(),
            b0 >= c_instr() * (buf@.len() + 1),
            b0 - bud.n() <= 12 * pos + 1,
            rfc_decoder_stream(buf@) == add_ok(rfc_decoder_stream(buf@.skip(pos as int)), pos as nat),
        decreases buf.len() - pos,
    {
        tick(Tracked(bud), 1);
        if buf[pos] & 0xC0 != 0x40 {
            return Err(QPACK_DECODER_STREAM_ERROR);
        }
        let rest = slice_subrange(buf, pos, buf.len());
        proof {
            assert(rest@ =~= buf@.skip(pos as int));
            lemma_prefix_int_consumed(6, rest@);
        }
        let pi = parse_prefix_int_w_b(6, rest, Tracked(bud));
        match pi {
            PrefixInt::Incomplete => {
                return Ok(pos);
            },
            PrefixInt::TooLarge => {
                return Err(QPACK_DECODER_STREAM_ERROR);
            },
            PrefixInt::Value { value: _, consumed } => {
                proof {
                    lemma_skip_skip(buf@, pos as int, consumed as int);
                }
                pos += consumed;
            },
        }
    }
    proof {
        assert(buf@.skip(pos as int).len() == 0);
    }
    Ok(pos)
}

/// Split: once `b` scans to `Ok(n)`, bytes appended after it are scanned as if the first `n`
/// (complete instructions) were gone.
pub proof fn lemma_decoder_stream_split(b: Seq<u8>, t: Seq<u8>)
    requires
        rfc_decoder_stream(b) is Ok,
    ensures
        ({
            let n = rfc_decoder_stream(b)->Ok_0;
            &&& n <= b.len()
            &&& b.len() - n <= 1 + PREFIX_INT_MAX_CONT
            &&& rfc_decoder_stream(b + t) == add_ok(rfc_decoder_stream(b.skip(n as int) + t), n)
        }),
    decreases b.len(),
{
    hide(rfc_prefix_int);
    assert(b.skip(0) =~= b);
    if b.len() > 0 && b[0] & 0xC0u8 == 0x40u8 {
        assert((b + t)[0] == b[0]);
        lemma_prefix_int_consumed(6, b);
        if rfc_prefix_int(6, b) is Incomplete {
            lemma_prefix_int_incomplete_len(6, b);
        }
        if let PrefixIntSpec::Value { value: _, consumed: c } = rfc_prefix_int(6, b) {
            lemma_prefix_int_append(6, b, t);
            let s = b.skip(c as int);
            lemma_decoder_stream_split(s, t);
            let m = rfc_decoder_stream(s)->Ok_0;
            assert((b + t).skip(c as int) =~= s + t);
            lemma_skip_skip(b, c as int, m as int);
        }
    } else if b.len() == 0 {
        assert(b + t =~= t);
    }
}

/// An encoder-stream error is decided by the bytes so far: what follows does not change it.
pub proof fn lemma_encoder_stream_err(b: Seq<u8>, t: Seq<u8>)
    requires
        rfc_encoder_stream(b) is Err,
    ensures
        rfc_encoder_stream(b + t) == rfc_encoder_stream(b),
    decreases b.len(),
{
    hide(rfc_prefix_int);
    assert((b + t)[0] == b[0]);
    if b[0] & 0xE0u8 == 0x20u8 {
        lemma_prefix_int_settled(5, b, t);
        if let PrefixIntSpec::Value { value, consumed: c } = rfc_prefix_int(5, b) {
            if value == 0 {
                lemma_prefix_int_consumed(5, b);
                assert((b + t).skip(c as int) =~= b.skip(c as int) + t);
                lemma_encoder_stream_err(b.skip(c as int), t);
            }
        }
    }
}

/// A decoder-stream error is decided by the bytes so far: what follows does not change it.
pub proof fn lemma_decoder_stream_err(b: Seq<u8>, t: Seq<u8>)
    requires
        rfc_decoder_stream(b) is Err,
    ensures
        rfc_decoder_stream(b + t) == rfc_decoder_stream(b),
    decreases b.len(),
{
    hide(rfc_prefix_int);
    assert((b + t)[0] == b[0]);
    if b[0] & 0xC0u8 == 0x40u8 {
        lemma_prefix_int_settled(6, b, t);
        if let PrefixIntSpec::Value { value: _, consumed: c } = rfc_prefix_int(6, b) {
            lemma_prefix_int_consumed(6, b);
            assert((b + t).skip(c as int) =~= b.skip(c as int) + t);
            lemma_decoder_stream_err(b.skip(c as int), t);
        }
    }
}

} // verus!
