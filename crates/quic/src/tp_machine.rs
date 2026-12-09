//! The transport parameters byte by byte (9b5 P7, spec half): a machine over `rfc_tp_from`'s fold, proved equal to
//! `rfc_transport_params` on the whole value and independent of how the bytes are split. Per parameter it reads the
//! ID token, then the length token, then counts the value past, keeping it only for an ID at most 0x10 (at most
//! `MAX_CID_LEN` bytes; a longer value of such an ID can never apply). `len > rem` is decided at the length token from
//! the blob's length. A failure sets `err`, kept to the end (D1); `rem == 0` means every byte was fed.
use vstd::prelude::*;
// The next three are used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::*;
use crate::tp::*;

verus! {

/// The machine's state. `ph`: 0 reads the ID token, 1 the length token, 2 the value.
pub struct TpS {
    /// The token so far.
    pub tok: Seq<u8>,
    pub ph: u8,
    pub id: u64,
    /// The value bytes still to come (`ph == 2`).
    pub len: nat,
    /// The blob bytes still to come.
    pub rem: nat,
    /// The value so far, kept only for an ID at most 0x10.
    pub val: Seq<u8>,
    pub t: SpecTp,
    pub seen: u32,
    /// The IDs above 0x10 so far; a repeat is an error at the blob's end (§7.4).
    pub unk: Seq<u64>,
    pub err: bool,
}

/// Before the first byte of a blob of `n` bytes.
pub open spec fn tp_init(n: nat) -> TpS {
    TpS {
        tok: Seq::empty(),
        ph: 0,
        id: 0,
        len: 0,
        rem: n,
        val: Seq::empty(),
        t: spec_default_tp(),
        seen: 0,
        unk: Seq::empty(),
        err: false,
    }
}

/// The parameter's end: its value applied, and the next parameter's ID next.
pub open spec fn tp_end(s: TpS, from_client: bool) -> TpS {
    match rfc_tp_apply(s.id, s.val, from_client, s.t, s.seen) {
        None => TpS { err: true, ..s },
        Some((t, seen)) => TpS {
            tok: Seq::empty(),
            ph: 0,
            len: 0,
            val: Seq::empty(),
            t,
            seen,
            unk: tp_unk_next(s.id, s.unk),
            ..s
        },
    }
}

/// A token decoded to `x`: the ID, or the length, decided against the blob bytes left.
pub open spec fn tp_got(s: TpS, x: u64, from_client: bool) -> TpS {
    let s = TpS { tok: Seq::empty(), ..s };
    if s.ph == 0 {
        TpS { ph: 1, id: x, ..s }
    } else if x > s.rem || (s.id <= TP_RETRY_SOURCE_CONNECTION_ID && x > MAX_CID_LEN) {
        TpS { err: true, ..s }
    } else if x == 0 {
        tp_end(TpS { val: Seq::empty(), ..s }, from_client)
    } else {
        TpS { ph: 2, len: x as nat, val: Seq::empty(), ..s }
    }
}

/// A byte of the ID or length token.
pub open spec fn tp_tok(s: TpS, b: u8, from_client: bool) -> TpS {
    let tok = s.tok.push(b);
    match rfc_varint_decode(tok) {
        None => TpS { tok, ..s },
        Some((_, x)) => tp_got(s, x, from_client),
    }
}

/// A value byte.
pub open spec fn tp_val(s: TpS, b: u8, from_client: bool) -> TpS {
    let val = if s.id <= TP_RETRY_SOURCE_CONNECTION_ID {
        s.val.push(b)
    } else {
        s.val
    };
    if s.len <= 1 {
        tp_end(TpS { val, ..s }, from_client)
    } else {
        TpS { len: (s.len - 1) as nat, val, ..s }
    }
}

/// One byte of the blob.
pub open spec fn tp_step(s: TpS, b: u8, from_client: bool) -> TpS {
    let s = TpS {
        rem: if s.rem == 0 {
            0
        } else {
            (s.rem - 1) as nat
        },
        ..s
    };
    if s.err {
        s
    } else if s.ph < 2 {
        tp_tok(s, b, from_client)
    } else {
        tp_val(s, b, from_client)
    }
}

/// The bytes `q` fed one at a time.
pub open spec fn tp_run(s: TpS, q: Seq<u8>, from_client: bool) -> TpS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        tp_step(tp_run(s, q.drop_last(), from_client), q.last(), from_client)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# TRANSPORT_PARAMETER_ERROR (0x08):  An endpoint received transport
//# parameters that were badly formatted, included an invalid value,
//# omitted a mandatory transport parameter, included a forbidden
//# transport parameter, or were otherwise in error.
/// The parameters once the whole blob is fed (`rem == 0`): a failure, or a parameter cut short, is
/// TRANSPORT_PARAMETER_ERROR, exactly `rfc_transport_params`'s `Err` (`theorem_tp`).
pub open spec fn tp_result(s: TpS) -> Result<SpecTp, u64> {
    if s.err || s.ph != 0 || s.tok.len() != 0 || tp_dup(s.unk) {
        Err(TRANSPORT_PARAMETER_ERROR)
    } else {
        Ok(s.t)
    }
}

// =============================================================================
// Proofs
// =============================================================================

/// Chunking independence: feeding `a` then `b` is feeding `a + b`.
pub proof fn theorem_tp_run_concat(s: TpS, a: Seq<u8>, b: Seq<u8>, from_client: bool)
    ensures
        tp_run(tp_run(s, a, from_client), b, from_client) == tp_run(s, a + b, from_client),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_tp_run_concat(s, a, b.drop_last(), from_client);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A failure stays.
proof fn lemma_tp_err(s: TpS, q: Seq<u8>, from_client: bool)
    requires
        s.err,
    ensures
        tp_run(s, q, from_client).err,
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_tp_err(s, q.drop_last(), from_client);
    }
}

/// A proper prefix of a varint's bytes does not decode.
proof fn lemma_decode_part(c: Seq<u8>, j: int)
    requires
        1 <= j <= c.len(),
        rfc_varint_decode(c) matches Some((n, _)) ==> j < n,
    ensures
        rfc_varint_decode(c.take(j)) is None,
{
    assert(c.take(j)[0] == c[0]);
}

/// A varint's own bytes decode as it does.
proof fn lemma_decode_whole(c: Seq<u8>)
    requires
        rfc_varint_decode(c) is Some,
    ensures
        rfc_varint_decode(c.take(rfc_varint_decode(c).unwrap().0 as int)) == rfc_varint_decode(c),
{
    lemma_decode_len_bounds(c);
    let n = rfc_varint_decode(c).unwrap().0 as int;
    assert(c.take(n)[0] == c[0]);
    assert(c.take(n).subrange(1, n) =~= c.subrange(1, n));
}

/// An ID above 0x10 is applied whatever its value.
proof fn lemma_apply_skipped(id: u64, v: Seq<u8>, w: Seq<u8>, from_client: bool, t: SpecTp, seen: u32)
    requires
        id > TP_RETRY_SOURCE_CONNECTION_ID,
    ensures
        rfc_tp_apply(id, v, from_client, t, seen) == rfc_tp_apply(id, w, from_client, t, seen),
{
}

/// No value longer than `MAX_CID_LEN` applies to an ID at most 0x10.
proof fn lemma_apply_long(id: u64, v: Seq<u8>, from_client: bool, t: SpecTp, seen: u32)
    requires
        id <= TP_RETRY_SOURCE_CONNECTION_ID,
        v.len() > MAX_CID_LEN,
    ensures
        rfc_tp_apply(id, v, from_client, t, seen) is None,
{
    lemma_decode_len_bounds(v);
}

/// The first `k` bytes of a token not yet complete are held in `tok`.
proof fn lemma_tp_tok_part(s: TpS, c: Seq<u8>, k: int, from_client: bool)
    requires
        !s.err,
        s.ph < 2,
        s.tok.len() == 0,
        0 <= k <= c.len(),
        k <= s.rem,
        k == 0 || (rfc_varint_decode(c) matches Some((n, _)) ==> k < n),
    ensures
        tp_run(s, c.take(k), from_client) == (TpS { tok: c.take(k), rem: (s.rem - k) as nat, ..s }),
    decreases k,
{
    if k == 0 {
        assert(s.tok =~= c.take(0));
    } else {
        lemma_tp_tok_part(s, c, k - 1, from_client);
        lemma_decode_part(c, k);
        assert(c.take(k).drop_last() =~= c.take(k - 1));
        assert(c.take(k - 1).push(c[k - 1]) =~= c.take(k));
    }
}

/// A token's bytes fed: it is decoded.
proof fn lemma_tp_tok(s: TpS, c: Seq<u8>, from_client: bool)
    requires
        !s.err,
        s.ph < 2,
        s.tok.len() == 0,
        rfc_varint_decode(c) is Some,
        rfc_varint_decode(c).unwrap().0 <= s.rem,
    ensures
        tp_run(s, c.take(rfc_varint_decode(c).unwrap().0 as int), from_client) == tp_got(
            TpS { rem: (s.rem - rfc_varint_decode(c).unwrap().0) as nat, ..s },
            rfc_varint_decode(c).unwrap().1,
            from_client,
        ),
{
    lemma_decode_len_bounds(c);
    let n = rfc_varint_decode(c).unwrap().0 as int;
    lemma_tp_tok_part(s, c, n - 1, from_client);
    lemma_decode_whole(c);
    assert(c.take(n).drop_last() =~= c.take(n - 1));
    assert(c.take(n - 1).push(c[n - 1]) =~= c.take(n));
    let s0 = TpS { tok: c.take(n - 1), rem: (s.rem - n) as nat, ..s };
    assert(TpS { tok: Seq::empty(), ..s0 } == TpS { tok: Seq::empty(), rem: (s.rem - n) as nat, ..s });
}

/// The bytes left end inside a token: the parameter is cut short.
proof fn lemma_tp_tok_short(s: TpS, c: Seq<u8>, from_client: bool)
    requires
        !s.err,
        s.ph < 2,
        s.tok.len() == 0,
        1 <= c.len() <= s.rem,
        rfc_varint_decode(c) is None,
    ensures
        tp_result(tp_run(s, c, from_client)) == Err::<SpecTp, u64>(TRANSPORT_PARAMETER_ERROR),
{
    lemma_tp_tok_part(s, c, c.len() as int, from_client);
    assert(c.take(c.len() as int) =~= c);
}

/// The value kept for `id`.
spec fn tp_keep(id: u64, q: Seq<u8>) -> Seq<u8> {
    if id <= TP_RETRY_SOURCE_CONNECTION_ID {
        q
    } else {
        Seq::empty()
    }
}

/// The first `k` bytes of a value not yet complete.
proof fn lemma_tp_val_part(s: TpS, c: Seq<u8>, k: int, from_client: bool)
    requires
        !s.err,
        s.ph == 2,
        s.val.len() == 0,
        0 <= k < s.len,
        k <= c.len(),
        k <= s.rem,
    ensures
        tp_run(s, c.take(k), from_client) == (TpS {
            len: (s.len - k) as nat,
            rem: (s.rem - k) as nat,
            val: tp_keep(s.id, c.take(k)),
            ..s
        }),
    decreases k,
{
    if k == 0 {
        assert(s.val =~= tp_keep(s.id, c.take(0)));
    } else {
        lemma_tp_val_part(s, c, k - 1, from_client);
        assert(c.take(k).drop_last() =~= c.take(k - 1));
        assert(c.take(k - 1).push(c[k - 1]) =~= c.take(k));
    }
}

/// A value's bytes fed: the parameter ends.
proof fn lemma_tp_val(s: TpS, c: Seq<u8>, from_client: bool)
    requires
        !s.err,
        s.ph == 2,
        s.val.len() == 0,
        1 <= s.len <= c.len(),
        s.len <= s.rem,
    ensures
        tp_run(s, c.take(s.len as int), from_client) == tp_end(
            TpS { len: 1, rem: (s.rem - s.len) as nat, val: tp_keep(s.id, c.take(s.len as int)), ..s },
            from_client,
        ),
{
    let k = s.len as int;
    lemma_tp_val_part(s, c, k - 1, from_client);
    assert(c.take(k).drop_last() =~= c.take(k - 1));
    assert(c.take(k - 1).push(c[k - 1]) =~= c.take(k));
}

/// D3's invariant for a fold: at a parameter boundary `p` of `b`, the machine resumes as `rfc_tp_from`.
proof fn lemma_tp_inv(b: Seq<u8>, p: int, s: TpS, from_client: bool)
    requires
        0 <= p <= b.len(),
        !s.err,
        s.ph == 0,
        s.tok.len() == 0,
        s.rem == b.len() - p,
    ensures
        tp_result(tp_run(s, b.skip(p), from_client)) == rfc_tp_from(b, p, from_client, s.t, s.seen, s.unk),
    decreases b.len() - p,
{
    let c = b.skip(p);
    if p < b.len() {
        if rfc_varint_decode(c) is None {
            lemma_tp_tok_short(s, c, from_client);
        } else {
            lemma_decode_len_bounds(c);
            let n = rfc_varint_decode(c).unwrap().0 as int;
            lemma_tp_tok(s, c, from_client);
            assert(c =~= c.take(n) + b.skip(p + n));
            theorem_tp_run_concat(s, c.take(n), b.skip(p + n), from_client);
            lemma_tp_inv_len(b, p + n, tp_run(s, c.take(n), from_client), from_client);
        }
    }
}

/// After the ID token at `q`: the length token, then the value, then the rest of `b`.
proof fn lemma_tp_inv_len(b: Seq<u8>, q: int, s: TpS, from_client: bool)
    requires
        0 <= q <= b.len(),
        !s.err,
        s.ph == 1,
        s.tok.len() == 0,
        s.rem == b.len() - q,
    ensures
        tp_result(tp_run(s, b.skip(q), from_client)) == match rfc_vint(b, q) {
            None => Err(TRANSPORT_PARAMETER_ERROR),
            Some((len, r)) => match rfc_bytes(b, r, len as int) {
                None => Err(TRANSPORT_PARAMETER_ERROR),
                Some((v, e)) => match rfc_tp_apply(s.id, v, from_client, s.t, s.seen) {
                    None => Err(TRANSPORT_PARAMETER_ERROR),
                    Some((t2, seen2)) => rfc_tp_from(b, e, from_client, t2, seen2, tp_unk_next(s.id, s.unk)),
                },
            },
        },
    decreases b.len() - q,
{
    hide(rfc_tp_apply);
    hide(rfc_tp_from);
    let c = b.skip(q);
    if q == b.len() {
        assert(c.len() == 0);
    } else if rfc_varint_decode(c) is None {
        lemma_tp_tok_short(s, c, from_client);
    } else {
        lemma_decode_len_bounds(c);
        let n = rfc_varint_decode(c).unwrap().0 as int;
        let x = rfc_varint_decode(c).unwrap().1;
        let r = q + n;
        lemma_tp_tok(s, c, from_client);
        let s1 = tp_run(s, c.take(n), from_client);
        assert(c =~= c.take(n) + b.skip(r));
        theorem_tp_run_concat(s, c.take(n), b.skip(r), from_client);
        if x > b.len() - r {
            lemma_tp_err(s1, b.skip(r), from_client);
        } else if s.id <= TP_RETRY_SOURCE_CONNECTION_ID && x > MAX_CID_LEN {
            lemma_tp_err(s1, b.skip(r), from_client);
            lemma_apply_long(s.id, b.subrange(r, r + x), from_client, s.t, s.seen);
        } else if x == 0 {
            assert(b.subrange(r, r) =~= Seq::<u8>::empty());
            if s1.err {
                lemma_tp_err(s1, b.skip(r), from_client);
            } else {
                lemma_tp_inv(b, r, s1, from_client);
            }
        } else {
            lemma_tp_inv_value(b, r, s1, from_client);
        }
    }
}

/// After the length token at `r`: the value, then the rest of `b`.
proof fn lemma_tp_inv_value(b: Seq<u8>, r: int, s: TpS, from_client: bool)
    requires
        0 <= r,
        !s.err,
        s.ph == 2,
        s.val.len() == 0,
        1 <= s.len,
        r + s.len <= b.len(),
        s.rem == b.len() - r,
    ensures
        tp_result(tp_run(s, b.skip(r), from_client)) == match rfc_tp_apply(
            s.id,
            b.subrange(r, r + s.len),
            from_client,
            s.t,
            s.seen,
        ) {
            None => Err(TRANSPORT_PARAMETER_ERROR),
            Some((t2, seen2)) => rfc_tp_from(b, r + s.len, from_client, t2, seen2, tp_unk_next(s.id, s.unk)),
        },
    decreases b.len() - r,
{
    hide(rfc_tp_from);
    hide(rfc_tp_apply);
    let c = b.skip(r);
    let e = r + s.len;
    let v = b.subrange(r, e);
    lemma_tp_val(s, c, from_client);
    assert(c.take(s.len as int) =~= v);
    if s.id > TP_RETRY_SOURCE_CONNECTION_ID {
        lemma_apply_skipped(s.id, tp_keep(s.id, v), v, from_client, s.t, s.seen);
    }
    let s1 = tp_run(s, c.take(s.len as int), from_client);
    assert(c =~= c.take(s.len as int) + b.skip(e));
    theorem_tp_run_concat(s, c.take(s.len as int), b.skip(e), from_client);
    if s1.err {
        lemma_tp_err(s1, b.skip(e), from_client);
    } else {
        lemma_tp_inv(b, e, s1, from_client);
    }
}

/// The unit theorem (D3 c): the whole blob fed byte by byte gives `rfc_transport_params`.
pub proof fn theorem_tp(b: Seq<u8>, from_client: bool)
    ensures
        tp_result(tp_run(tp_init(b.len()), b, from_client)) == rfc_transport_params(b, from_client),
{
    lemma_tp_inv(b, 0, tp_init(b.len()), from_client);
    assert(b.skip(0) =~= b);
}

} // verus!
