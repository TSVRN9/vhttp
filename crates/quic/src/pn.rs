//! Packet number encoding and decoding (RFC 9000 §17.1, Appendix A.2 and A.3).
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[allow(unused_imports)]
use crate::codes::*;

verus! {

// =============================================================================
// RFC 9000 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# Prior to receiving an acknowledgment for a packet number space, the
//# full packet number MUST be included; it is not to be truncated, as
//# described below.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# After an acknowledgment is received for a packet number space, the
//# sender MUST use a packet number size able to represent more than
//# twice as large a range as the difference between the largest
//# acknowledged packet number and the packet number being sent.
//
//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.2
//# if largest_acked is None:
//# num_unacked = full_pn + 1
//# else:
//# num_unacked = full_pn - largest_acked
/// An `n`-byte packet number field (1..=4) is acceptable for `full`. The prose overrides
/// Appendix A.2's `log` pseudocode at exact powers of two.
pub open spec fn pn_len_ok(full: u64, largest_acked: Option<u64>, n: nat) -> bool {
    1 <= n <= 4 && match largest_acked {
        None => pow2(8 * n) > full,
        Some(a) => pow2(8 * n) > 2 * ((full as int) - (a as int)),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.3
//# expected_pn  = largest_pn + 1
/// `largest_pn + 1`, or 0 before any packet has been processed.
pub open spec fn expected_pn(largest: Option<u64>) -> int {
    match largest {
        None => 0,
        Some(l) => l as int + 1,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.3
//# pn_win       = 1 << pn_nbits
//# pn_hwin      = pn_win / 2
//# pn_mask      = pn_win - 1
//
//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.3
//# candidate_pn = (expected_pn & ~pn_mask) | truncated_pn
//# if candidate_pn <= expected_pn - pn_hwin and
//# candidate_pn < (1 << 62) - pn_win:
//# return candidate_pn + pn_win
//# if candidate_pn > expected_pn + pn_hwin and
//# candidate_pn >= pn_win:
//# return candidate_pn - pn_win
//# return candidate_pn
/// Figure 47 over unbounded integers. `(x & ~mask) | t` is written `x - x % win + t`, which
/// is the same whenever `t < win`.
pub open spec fn rfc_decode_pn(largest: Option<u64>, truncated: u64, nbits: nat) -> int
    recommends
        truncated < pow2(nbits),
{
    let expected = expected_pn(largest);
    let win = pow2(nbits) as int;
    let hwin = win / 2;
    let candidate = expected - expected % win + truncated as int;
    if candidate <= expected - hwin && candidate < pow2(62) as int - win {
        candidate + win
    } else if candidate > expected + hwin && candidate >= win {
        candidate - win
    } else {
        candidate
    }
}

// =============================================================================
// Proofs
// =============================================================================

/// The decoded packet number lies in `0..=PN_MAX` whenever the largest one processed is below
/// `PN_MAX`: `expected - expected % win` is a multiple of `win` below `2^62`, so it is at most
/// `2^62 - win`, and the `+ win` step is guarded.
pub proof fn lemma_decode_pn_bound(largest: Option<u64>, truncated: u64, pn_len: u8)
    requires
        1 <= pn_len <= 4,
        truncated < pow2(8 * pn_len as nat),
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        0 <= rfc_decode_pn(largest, truncated, 8 * pn_len as nat) <= PN_MAX,
{
    lemma2_to64();
    lemma2_to64_rest();
    let nb = 8 * pn_len as nat;
    lemma_pow2_adds(nb, (62 - nb) as nat);
    lemma_pow2_pos((62 - nb) as nat);
    let win = pow2(nb) as int;
    let m = pow2((62 - nb) as nat) as int;
    assert(win >= 256);
    assert(m * win == pow2(62)) by (nonlinear_arith)
        requires
            pow2(62) == pow2(nb) * pow2((62 - nb) as nat),
            win == pow2(nb),
            m == pow2((62 - nb) as nat),
    ;
    let e = expected_pn(largest);
    assert(0 <= e < pow2(62));
    let q = e / win;
    assert(e - e % win == q * win && q >= 0) by (nonlinear_arith)
        requires
            q == e / win,
            win > 0,
            e >= 0,
    ;
    // Two steps: the single query flips past the rlimit when pn_encode_len gains its first outside caller.
    assert(q < m) by (nonlinear_arith)
        requires
            q * win < m * win,
            win > 0,
    ;
    assert(q * win + win <= m * win) by (nonlinear_arith)
        requires
            q + 1 <= m,
            win > 0,
    ;
}

/// A packet number sent with a length `pn_len_ok` accepts decodes back to itself at a receiver
/// that has processed every acknowledged packet but not this one: its largest `l` is at least
/// the sender's largest acknowledged `a` and below `full`. Before any ACK (`None`), the
/// receiver's expected number is at most `full`.
pub proof fn theorem_pn_len_decodes(
    full: u64,
    largest_acked: Option<u64>,
    pn_len: u8,
    largest: Option<u64>,
)
    requires
        1 <= pn_len <= 4,
        full <= PN_MAX,
        pn_len_ok(full, largest_acked, pn_len as nat),
        largest_acked matches Some(a) ==> largest matches Some(l) && a <= l < full,
        largest_acked is None ==> expected_pn(largest) <= full,
    ensures
        rfc_decode_pn(largest, ((full as nat) % pow2(8 * pn_len as nat)) as u64, 8 * pn_len as nat)
            == full as int,
{
    lemma2_to64();
    lemma2_to64_rest();
    let nb = 8 * pn_len as nat;
    lemma_pow2_adds((nb - 1) as nat, 1);
    assert(pow2(nb) == 2 * pow2((nb - 1) as nat));
    match largest_acked {
        Some(a) => {
            theorem_decode_pn_recovers(full, largest, pn_len);
        },
        None => {
            let win = pow2(nb) as int;
            let e = expected_pn(largest);
            assert((full as int) % win == full as int) by {
                lemma_small_mod(full as nat, win as nat);
            }
            assert(e % win == e) by {
                lemma_small_mod(e as nat, win as nat);
            }
        },
    }
}

// =============================================================================
// Executable code
// =============================================================================

/// Smallest acceptable length in bytes; `None` when even 4 bytes cannot cover the range
/// (more than 2^31 packets unacknowledged, an internal limit for the caller). The choice is `pn_len_fit`, a CT root;
/// only its accept bit, whether a length fits, is branched on here.
pub fn pn_encode_len(full: u64, largest_acked: Option<u64>) -> (r: Option<u8>)
    requires
        full <= PN_MAX,
        largest_acked is Some ==> largest_acked->0 < full,
    ensures
        r matches Some(n) ==> pn_len_ok(full, largest_acked, n as nat) && forall|m: nat|
            1 <= m < n ==> !pn_len_ok(full, largest_acked, m),
        r is None ==> !pn_len_ok(full, largest_acked, 4),
        r is None ==> forall|m: nat| 1 <= m <= 4 ==> !pn_len_ok(full, largest_acked, m),
        // A receiver that has every acknowledged packet and not this one decodes it (`theorem_pn_len_decodes`).
        r matches Some(n) ==> forall|l: Option<u64>|
            (match largest_acked {
                Some(a) => l is Some && a <= l->0 < full,
                None => expected_pn(l) <= full,
            }) ==> #[trigger] rfc_decode_pn(l, ((full as nat) % pow2(8 * n as nat)) as u64, 8 * n as nat) == full as int,
{
    // the variant becomes a plain flag here, so the CT root selects over it under a mask (CTMIR-A1)
    let (acked, la) = match largest_acked {
        Some(a) => (true, a),
        None => (false, 0u64),
    };
    assert(acked_opt(acked, la) == largest_acked);
    let (fits, n) = pn_len_fit(full, acked, la);
    if fits {
        proof {
            assert forall|l: Option<u64>|
                (match largest_acked {
                    Some(a) => l is Some && a <= l->0 < full,
                    None => expected_pn(l) <= full,
                }) implies #[trigger] rfc_decode_pn(l, ((full as nat) % pow2(8 * n as nat)) as u64, 8 * n as nat)
                == full as int by {
                theorem_pn_len_decodes(full, largest_acked, n, l);
            }
        }
        Some(n)
    } else {
        None
    }
}

/// `pn_encode_len`'s value for the room a packet has: the length chosen, 4 when none fits (the caller closes on it
/// later). No branch: the selection is the CT root `pn_len_fit`'s.
pub fn pn_room_len(full: u64, largest_acked: Option<u64>) -> (r: u8)
    requires
        full <= PN_MAX,
        largest_acked is Some ==> largest_acked->0 < full,
    ensures
        1 <= r <= 4,
        forall|m: nat| 1 <= m < r ==> !pn_len_ok(full, largest_acked, m),
        pn_len_ok(full, largest_acked, r as nat) || r == 4,
{
    let (acked, la) = match largest_acked {
        Some(a) => (true, a),
        None => (false, 0u64),
    };
    assert(acked_opt(acked, la) == largest_acked);
    pn_len_fit(full, acked, la).1
}

/// The largest acknowledged packet number as `pn_len_sel` takes it: `la` when `acked`, else none.
pub open spec fn acked_opt(acked: bool, la: u64) -> Option<u64> {
    if acked { Some(la) } else { None }
}

/// `(x & mask) | (y & !mask)` picks `x` under an all-ones mask and `y` under zero.
proof fn bv_pick(x: u64, y: u64, mask: u64)
    by (bit_vector)
    requires
        mask == 0xffff_ffff_ffff_ffffu64 || mask == 0u64,
    ensures
        (x & mask) | (y & !mask) == if mask == 0xffff_ffff_ffff_ffffu64 { x } else { y },
{
}

/// `pn_encode_len`'s choice, 0 when no length fits (RFC 9001 §9.5: sending must not reveal the packet number or its
/// encoded size; a CT root, tools/ct-driver/manifest-parsers.txt): every candidate length is tested and, as fitting is
/// monotone in the length, the shortest one counted out, with no branch, loop or index on the packet number. Whether a
/// packet was acknowledged (`acked`; `la` the largest, 0 when none) is a secret flag selected under a mask, not an
/// enum variant, which the CT claim would take as public (CTMIR-A1, docs/rca/2026-12-18-ct-secret-shape-public.md).
#[ct::secret(full, acked, la)]
pub fn pn_len_sel(full: u64, acked: bool, la: u64) -> (r: u8)
    requires
        full <= PN_MAX,
        acked ==> la < full,
        !acked ==> la == 0,
    ensures
        r <= 4,
        r != 0 ==> pn_len_ok(full, acked_opt(acked, la), r as nat) && forall|m: nat|
            1 <= m < r ==> !pn_len_ok(full, acked_opt(acked, la), m),
        r == 0 ==> forall|m: nat| 1 <= m <= 4 ==> !pn_len_ok(full, acked_opt(acked, la), m),
{
    proof {
        lemma2_to64();
    }
    let ghost largest_acked = acked_opt(acked, la);
    // the quantity each candidate's 2^(8n) must exceed: 2 * (full - la) when acknowledged, else full
    let x = 2 * (full - la);
    let mask = (acked as u64) * 0xffff_ffff_ffff_ffffu64;
    let d = (x & mask) | (full & !mask);
    proof {
        bv_pick(x, full, mask);
    }
    let c1 = lt_bit(d, 0x100);
    let c2 = lt_bit(d, 0x1_0000);
    let c3 = lt_bit(d, 0x100_0000);
    let c4 = lt_bit(d, 0x1_0000_0000);
    let r = ((5 - (c1 + c2 + c3 + c4)) * c4) as u8;
    proof {
        assert forall|m: nat| 1 <= m <= 4 implies #[trigger] pn_len_ok(full, largest_acked, m) == (pow2(8 * m) > d) by {
            assert(m == 1 || m == 2 || m == 3 || m == 4);
        }
    }
    r
}

/// `pn_len_sel` with its two outcomes apart (a CT root): whether a length fits, and the length, 4 when none does. The
/// length is selected under a mask, so a caller branches on the accept bit alone and never on the length.
#[ct::secret(full, acked, la)]
pub fn pn_len_fit(full: u64, acked: bool, la: u64) -> (r: (bool, u8))
    requires
        full <= PN_MAX,
        acked ==> la < full,
        !acked ==> la == 0,
    ensures
        1 <= r.1 <= 4,
        forall|m: nat| 1 <= m < r.1 ==> !pn_len_ok(full, acked_opt(acked, la), m),
        r.0 ==> pn_len_ok(full, acked_opt(acked, la), r.1 as nat),
        !r.0 ==> r.1 == 4 && !pn_len_ok(full, acked_opt(acked, la), 4),
{
    let n = pn_len_sel(full, acked, la);
    // 1 when no length fits
    let z = lt_bit(n as u64, 1);
    (z == 0, (n as u64 + 4 * z) as u8)
}

/// The padding of a packet whose packet number (`pn_len` bytes), frames (`f` bytes) and padding so far (`pad`) must
/// span at least `min` bytes (a CT root, RFC 9001 §9.5): `max(pad, min - pn_len - f)`, selected under a mask, so
/// neither a branch nor the work depends on `pn_len`.
#[ct::secret(pn_len, pad)] #[ct::public(f, min)]
pub fn pad_to(pn_len: u8, f: usize, pad: usize, min: usize) -> (r: usize)
    requires
        pn_len <= 4,
        f <= 0x1_0000,
        pad <= 0x1_0000,
        min <= 0x1_0000,
    ensures
        r == if pn_len + f + pad < min { min - pn_len - f } else { pad as int },
{
    let used = pn_len as u64 + f as u64;
    let lt = lt_bit(used + pad as u64, min as u64);
    proof {
        assert(lt == 0 || lt == 1);
        assert(lt * min <= min && lt * used <= used && (1 - lt) * pad <= pad) by (nonlinear_arith)
            requires
                lt == 0 || lt == 1,
        ;
        if lt == 1 {
            assert(lt * min == min && lt * used == used && (1 - lt) * pad == 0) by (nonlinear_arith)
                requires
                    lt == 1,
            ;
        } else {
            assert(lt * min == 0 && lt * used == 0 && (1 - lt) * pad == pad) by (nonlinear_arith)
                requires
                    lt == 0,
            ;
        }
    }
    ((1 - lt) * pad as u64 + (lt * min as u64 - lt * used)) as usize
}

/// The frame room in `left` bytes after `fixed` bytes of header, tag and slack and a `pn_len`-byte packet number (a CT
/// root, RFC 9001 §9.5): whether they fit, and the room, 0 when they do not.
#[ct::secret(pn_len)] #[ct::public(left, fixed)]
pub fn room_after_pn(left: usize, fixed: usize, pn_len: u8) -> (r: (bool, usize))
    requires
        pn_len <= 4,
        left <= 0x1_0000,
        fixed <= 0x1_0000,
    ensures
        r.0 == (fixed + pn_len <= left),
        r.1 == if fixed + pn_len <= left { left - fixed - pn_len } else { 0 },
{
    let need = fixed as u64 + pn_len as u64;
    let ok = 1 - lt_bit(left as u64, need);
    proof {
        assert(ok * left <= left && ok * need <= need) by (nonlinear_arith)
            requires
                ok == 0 || ok == 1,
        ;
        if ok == 1 {
            assert(ok * left == left && ok * need == need) by (nonlinear_arith)
                requires
                    ok == 1,
            ;
        } else {
            assert(ok * left == 0 && ok * need == 0) by (nonlinear_arith)
                requires
                    ok == 0,
            ;
        }
    }
    (ok == 1, (ok * left as u64 - ok * need) as usize)
}

proof fn bv_lt_bit(a: u64, b: u64)
    by (bit_vector)
    requires
        a < 0x8000_0000_0000_0000u64,
        b < 0x8000_0000_0000_0000u64,
    ensures
        a.wrapping_sub(b) >> 63u64 <= 1,
        (a.wrapping_sub(b) >> 63u64 == 1) == (a < b),
{
}

proof fn bv_bits(x: u64, y: u64, w: u64)
    by (bit_vector)
    requires
        x <= 1,
        y <= 1,
    ensures
        x & y <= 1,
        (x & y == 1) == (x == 1 && y == 1),
        w & 0u64.wrapping_sub(x) == if x == 1 {
            w
        } else {
            0u64
        },
{
}

/// 1 when `a < b`, else 0, without a branch: the borrow out of `a - b`.
#[ct::secret(a, b)]
fn lt_bit(a: u64, b: u64) -> (r: u64)
    requires
        a < 0x8000_0000_0000_0000u64,
        b < 0x8000_0000_0000_0000u64,
    ensures
        r <= 1,
        (r == 1) == (a < b),
{
    proof {
        bv_lt_bit(a, b);
    }
    a.wrapping_sub(b) >> 63
}

/// All ones when `x == k`, else 0, without a branch (two borrow bits).
#[ct::secret(x, k)]
fn eq_mask(x: u64, k: u64) -> (r: u64)
    requires
        x < 0x8000_0000_0000_0000u64,
        k < 0x8000_0000_0000_0000u64,
    ensures
        r == if x == k { u64::MAX } else { 0u64 },
{
    let a = lt_bit(x, k);
    let b = lt_bit(k, x);
    proof {
        bv_bits((1 - a) as u64, (1 - b) as u64, 0);
    }
    let e = (1 - a) & (1 - b);
    assert(0u64.wrapping_sub(1) == u64::MAX && 0u64.wrapping_sub(0) == 0u64) by (bit_vector);
    0u64.wrapping_sub(e)
}

/// `[a, b, c, d][n - 1]`, selected under masks: no branch, index or shift on the secret `n`.
#[ct::secret(n, a, b, c, d)]
pub(crate) fn pick4(n: u8, a: u64, b: u64, c: u64, d: u64) -> (r: u64)
    requires
        1 <= n <= 4,
    ensures
        r == if n == 1 { a } else if n == 2 { b } else if n == 3 { c } else { d },
{
    let x = n as u64;
    let m1 = eq_mask(x, 1);
    let m2 = eq_mask(x, 2);
    let m3 = eq_mask(x, 3);
    let m4 = eq_mask(x, 4);
    let r = (a & m1) | (b & m2) | (c & m3) | (d & m4);
    proof {
        bv_pick4(a, b, c, d);
    }
    r
}

proof fn bv_pick4(a: u64, b: u64, c: u64, d: u64)
    by (bit_vector)
    ensures
        (a & 0xffff_ffff_ffff_ffffu64) | (b & 0u64) | (c & 0u64) | (d & 0u64) == a,
        (a & 0u64) | (b & 0xffff_ffff_ffff_ffffu64) | (c & 0u64) | (d & 0u64) == b,
        (a & 0u64) | (b & 0u64) | (c & 0xffff_ffff_ffff_ffffu64) | (d & 0u64) == c,
        (a & 0u64) | (b & 0u64) | (c & 0u64) | (d & 0xffff_ffff_ffff_ffffu64) == d,
{
}

/// The window `1 << 8n` for `n` packet number bytes, its half, and its low-bits mask.
proof fn lemma_win(n: u8, e: u64)
    requires
        1 <= n <= 4,
    ensures
        ({
            let w = 1u64 << (8 * n) as u64;
            &&& w == pow2(8 * n as nat)
            &&& 256 <= w <= 0x1_0000_0000
            &&& w >> 1u64 == w / 2
            &&& e & ((w - 1) as u64) == e % w
        }),
{
    lemma2_to64();
    if n == 1 {
        assert(1u64 << 8u64 == 0x100u64) by (bit_vector);
        assert(e & 0xffu64 == e % 0x100u64) by (bit_vector);
    } else if n == 2 {
        assert(1u64 << 16u64 == 0x1_0000u64) by (bit_vector);
        assert(e & 0xffffu64 == e % 0x1_0000u64) by (bit_vector);
    } else if n == 3 {
        assert(1u64 << 24u64 == 0x100_0000u64) by (bit_vector);
        assert(e & 0xff_ffffu64 == e % 0x100_0000u64) by (bit_vector);
    } else {
        assert(1u64 << 32u64 == 0x1_0000_0000u64) by (bit_vector);
        assert(e & 0xffff_ffffu64 == e % 0x1_0000_0000u64) by (bit_vector);
    }
    let w = 1u64 << (8 * n) as u64;
    assert(w >> 1u64 == w / 2) by (bit_vector);
}

//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.3
//# DecodePacketNumber(largest_pn, truncated_pn, pn_nbits):
/// The `u64` arithmetic never overflows: `expected <= 2^62 - 1` and `candidate <= 2^62 - 1`
/// (`lemma_decode_pn_bound`). No branch on the packet number or its length (RFC 9001 §9.5):
/// the window is selected under masks, `expected % win` a mask, and Figure 47's two adjustments are added
/// under masks from borrow bits (every operand is below 2^63), at most one of them nonzero.
#[ct::secret(truncated, pn_len)] #[ct::public(largest)]
#[verifier::spinoff_prover]
pub fn decode_pn(largest: Option<u64>, truncated: u64, pn_len: u8) -> (r: u64)
    requires
        1 <= pn_len <= 4,
        truncated < pow2(8 * pn_len as nat),
        largest matches Some(l) ==> l < PN_MAX,
    ensures
        r == rfc_decode_pn(largest, truncated, 8 * pn_len as nat),
        r <= PN_MAX,
{
    let expected: u64 = match largest {
        None => 0,
        Some(l) => l + 1,
    };
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        lemma_decode_pn_bound(largest, truncated, pn_len);
        lemma_win(pn_len, expected);
    }
    let win = pick4(pn_len, 0x100, 0x1_0000, 0x100_0000, 0x1_0000_0000);
    assert(win == 1u64 << (8 * pn_len) as u64) by {
        assert(1u64 << 8u64 == 0x100u64 && 1u64 << 16u64 == 0x1_0000u64 && 1u64 << 24u64 == 0x100_0000u64
            && 1u64 << 32u64 == 0x1_0000_0000u64) by (bit_vector);
    }
    let hwin = win >> 1;
    let low = expected & (win - 1);
    assert(low <= expected) by (nonlinear_arith)
        requires
            low == expected % win,
            win >= 256,
    ;
    // The subtraction and the add in bounds, stated so the proof does not hang on the solver's path (C11).
    assert(truncated < win && expected <= PN_MAX && low <= expected);
    let candidate = expected - low + truncated;
    let a = lt_bit(expected, candidate + hwin);
    let b = lt_bit(candidate, 0x4000_0000_0000_0000u64 - win);
    let c = lt_bit(expected + hwin, candidate);
    let d = lt_bit(candidate, win);
    proof {
        bv_bits((1 - a) as u64, b, win);
        bv_bits(c, (1 - d) as u64, win);
    }
    let up = (1 - a) & b;
    let down = c & (1 - d);
    proof {
        bv_bits(up, 0, win);
        bv_bits(down, 0, win);
    }
    candidate + (win & 0u64.wrapping_sub(up)) - (win & 0u64.wrapping_sub(down))
}

/// The big-endian value of the first `pn_len` of the 4 bytes `b`, reading all 4: the packet
/// number field and the 3 bytes after it (RFC 9001 §9.5; the header protection sample follows
/// them, so they exist). The four candidate values are selected under masks, with no branch, loop or shift on `pn_len`.
#[ct::secret(b, pn_len)]
pub fn read_pn_masked(b: &[u8], pn_len: u8) -> (r: u64)
    requires
        b.len() == 4,
        1 <= pn_len <= 4,
    ensures
        r as nat == be_val(b@.take(pn_len as int)),
        r < pow2(8 * pn_len as nat),
{
    let v = ((b[0] as u64) << 24u64) | ((b[1] as u64) << 16u64) | ((b[2] as u64) << 8u64) | (
    b[3] as u64);
    let r = pick4(pn_len, v >> 24u64, v >> 16u64, v >> 8u64, v);
    proof {
        let (x0, x1, x2, x3) = (b[0], b[1], b[2], b[3]);
        let s = b@.take(pn_len as int);
        reveal_with_fuel(be_val, 5);
        if pn_len == 1 {
            assert(r == x0 as u64) by (bit_vector)
                requires
                v == ((x0 as u64) << 24u64) | ((x1 as u64) << 16u64) | ((x2 as u64) << 8u64)
                    | (x3 as u64),
                    r == v >> 24u64,
            ;
            assert(s.drop_last() =~= Seq::<u8>::empty());
        } else if pn_len == 2 {
            assert(r == (x0 as u64) * 256 + x1 as u64) by (bit_vector)
                requires
                v == ((x0 as u64) << 24u64) | ((x1 as u64) << 16u64) | ((x2 as u64) << 8u64)
                    | (x3 as u64),
                    r == v >> 16u64,
            ;
            assert(s.drop_last().drop_last() =~= Seq::<u8>::empty());
        } else if pn_len == 3 {
            assert(r == ((x0 as u64) * 256 + x1 as u64) * 256 + x2 as u64) by (bit_vector)
                requires
                v == ((x0 as u64) << 24u64) | ((x1 as u64) << 16u64) | ((x2 as u64) << 8u64)
                    | (x3 as u64),
                    r == v >> 8u64,
            ;
            assert(s.drop_last().drop_last().drop_last() =~= Seq::<u8>::empty());
        } else {
            assert(r == (((x0 as u64) * 256 + x1 as u64) * 256 + x2 as u64) * 256
                + x3 as u64) by (bit_vector)
                requires
                v == ((x0 as u64) << 24u64) | ((x1 as u64) << 16u64) | ((x2 as u64) << 8u64)
                    | (x3 as u64),
                    r == v,
            ;
            assert(s.drop_last().drop_last().drop_last().drop_last() =~= Seq::<u8>::empty());
        }
        lemma_be_val_bound(s);
    }
    r
}

/// A decoder whose largest-processed packet number is within half a window of `full` recovers
/// `full` from its low `8 * pn_len` bits (the property Appendix A.3 is designed for).
pub proof fn theorem_decode_pn_recovers(full: u64, largest: Option<u64>, pn_len: u8)
    requires
        1 <= pn_len <= 4,
        full <= PN_MAX,
        expected_pn(largest) - pow2((8 * pn_len - 1) as nat) < full <= expected_pn(largest) + pow2(
            (8 * pn_len - 1) as nat,
        ),
    ensures
        rfc_decode_pn(largest, ((full as nat) % pow2(8 * pn_len as nat)) as u64, 8 * pn_len as nat)
            == full as int,
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds((8 * pn_len - 1) as nat, 1);
    let nb = 8 * pn_len as nat;
    let win = pow2(nb) as int;
    let hwin = win / 2;
    assert(win == 2 * pow2((8 * pn_len - 1) as nat));
    assert(hwin == pow2((8 * pn_len - 1) as nat));
    assert(win >= 256 && win <= 0x1_0000_0000);
    let e = expected_pn(largest);
    let t = full as int % win;
    let q = e / win;
    let r = e % win;
    let k = full as int / win;
    let cand = e - r + t;
    assert(e - r == q * win) by (nonlinear_arith)
        requires
            q == e / win,
            r == e % win,
            win > 0,
    ;
    assert(full as int == k * win + t) by (nonlinear_arith)
        requires
            k == full as int / win,
            t == full as int % win,
            win > 0,
    ;
    assert(0 <= t < win && 0 <= r < win);
    // (k - q) * win = (full - e) + (r - t), strictly between -1.5 win and 1.5 win
    let d = k - q;
    assert(d * win == (full as int - e) + (r - t)) by (nonlinear_arith)
        requires
            full as int == k * win + t,
            e == q * win + r,
            d == k - q,
    ;
    assert(-1 <= d <= 1) by (nonlinear_arith)
        requires
            d * win == (full as int - e) + (r - t),
            e - hwin < full as int <= e + hwin,
            win == 2 * hwin,
            hwin >= 128,
            0 <= t < win,
            0 <= r < win,
    ;
    assert(cand == q * win + t);
    assert(full as int == cand + d * win) by (nonlinear_arith)
        requires
            full as int == k * win + t,
            cand == q * win + t,
            d == k - q,
    ;
    if d == 0 {
    } else if d == 1 {
        assert(d == 1);
        assert(d * win == win) by (nonlinear_arith)
            requires
                d == 1,
        ;
        assert(full as int == cand + win);
    } else {
        assert(d == -1);
        assert(d * win == -win) by (nonlinear_arith)
            requires
                d == -1,
        ;
        assert(full as int == cand - win);
        assert(q >= 1) by (nonlinear_arith)
            requires
                d == k - q,
                d == -1,
                k >= 0,
        ;
        assert(cand >= win) by (nonlinear_arith)
            requires
                cand == q * win + t,
                q >= 1,
                t >= 0,
                win > 0,
        ;
    }
}

// =============================================================================
// Wire bytes (big-endian, low `n` bytes)
// =============================================================================

/// The low `n` bytes of `v`, big-endian.
pub open spec fn pn_be(v: u64, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        pn_be(v / 256, (n - 1) as nat).push((v % 256) as u8)
    }
}

/// The big-endian value of `s`.
pub open spec fn be_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        be_val(s.drop_last()) * 256 + s.last() as nat
    }
}

pub proof fn lemma_be_val_bound(s: Seq<u8>)
    ensures
        be_val(s) < pow2(8 * s.len()),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma2_to64();
    } else {
        lemma_be_val_bound(s.drop_last());
        lemma_pow2_adds(8 * (s.len() - 1) as nat, 8);
        lemma2_to64();
        assert(pow2(8 * s.len()) == pow2(8 * (s.len() - 1) as nat) * 256);
        assert(be_val(s) < pow2(8 * s.len())) by (nonlinear_arith)
            requires
                be_val(s) == be_val(s.drop_last()) * 256 + s.last() as nat,
                be_val(s.drop_last()) < pow2(8 * (s.len() - 1) as nat),
                s.last() < 256,
                pow2(8 * s.len()) == pow2(8 * (s.len() - 1) as nat) * 256,
        ;
    }
}

/// Writing the low `n` bytes of `full` and reading them back gives `full % 2^(8n)`.
pub proof fn lemma_pn_roundtrip(full: u64, n: nat)
    ensures
        pn_be(full, n).len() == n,
        be_val(pn_be(full, n)) == (full as nat) % pow2(8 * n),
    decreases n,
{
    if n == 0 {
        lemma2_to64();
    } else {
        lemma_pn_roundtrip(full / 256, (n - 1) as nat);
        let s = pn_be(full, n);
        assert(s.drop_last() =~= pn_be(full / 256, (n - 1) as nat));
        lemma_pow2_adds(8 * (n - 1) as nat, 8);
        lemma2_to64();
        let p = pow2(8 * (n - 1) as nat);
        assert(pow2(8 * n) == p * 256);
        assert(p > 0) by {
            lemma_pow2_pos(8 * (n - 1) as nat);
        }
        lemma_mod_breakdown(full as int, 256, p as int);
        assert(256 * p == p * 256) by (nonlinear_arith);
    }
}

/// Appends the low `pn_len` bytes of `full`, big-endian: all 4 low bytes are computed, and the
/// last `pn_len` of them are copied. No branch on `pn_len` or `full`; the copy length is
/// `pn_len` (residual, RFC 9001 §9.5).
#[ct::secret(full, pn_len, out)]
pub fn put_pn(full: u64, pn_len: u8, out: &mut Vec<u8>)
    requires
        1 <= pn_len <= 4,
    ensures
        final(out)@ == old(out)@ + pn_be(full, pn_len as nat),
{
    let ghost start = out@;
    let be: [u8; 4] = [
        (full / 0x100_0000 % 256) as u8,
        (full / 0x1_0000 % 256) as u8,
        (full / 0x100 % 256) as u8,
        (full % 256) as u8,
    ];
    let tail = slice_subrange(be.as_slice(), 4 - pn_len as usize, 4);
    out.extend_from_slice(tail);
    proof {
        let n = pn_len as nat;
        reveal_with_fuel(pn_be, 5);
        assert(full / 256 / 256 == full / 0x1_0000) by (nonlinear_arith);
        assert(full / 256 / 256 / 256 == full / 0x100_0000) by (nonlinear_arith);
        if n == 1 {
            assert(tail@ =~= pn_be(full, n));
        } else if n == 2 {
            assert(tail@ =~= pn_be(full, n));
        } else if n == 3 {
            assert(tail@ =~= pn_be(full, n));
        } else {
            assert(tail@ =~= pn_be(full, n));
        }
        assert(out@ =~= start + pn_be(full, n));
    }
}

/// Big-endian value of 1 to 4 bytes.
pub fn read_pn(b: &[u8]) -> (r: u64)
    requires
        1 <= b.len() <= 4,
    ensures
        r as nat == be_val(b@),
{
    let mut r: u64 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b.len() <= 4,
            r as nat == be_val(b@.take(i as int)),
        decreases b.len() - i,
    {
        proof {
            lemma_be_val_bound(b@.take(i as int));
            lemma2_to64();
            assert(b@.take(i as int + 1).drop_last() =~= b@.take(i as int));
            assert(pow2(8 * i as nat) <= pow2(32)) by {
                lemma_pow2_adds(8 * i as nat, 8 * (4 - i) as nat);
                lemma_pow2_pos(8 * (4 - i) as nat);
            }
        }
        r = r * 256 + b[i] as u64;
        i += 1;
    }
    proof {
        assert(b@.take(b.len() as int) =~= b@);
    }
    r
}

} // verus!
