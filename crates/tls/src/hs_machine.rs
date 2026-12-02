//! Handshake framing and Finished byte by byte (9b5 P1, P2, spec half): spec machines proved equal to
//! `rfc_next_message` and `rfc_finished` on the bytes seen and independent of how the bytes are split.
//! P1 keeps a header token of at most 4 bytes, the body length and the body bytes seen; it stops at the first
//! decision (a wrong type at byte 0, a length over `MAX_HS_BODY` at byte 4, or the body complete). P2 keeps the
//! first 32 body bytes and a count; `rfc_finished` decides from the count alone.
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::server_msgs::*;

verus! {

// =============================================================================
// P1: the handshake header and body count
// =============================================================================

/// The header token (at most 4 bytes), the body length (once the token is whole) and the body bytes seen.
pub struct HsS {
    pub tok: Seq<u8>,
    pub len: nat,
    pub seen: nat,
}

pub open spec fn hs_init() -> HsS {
    HsS { tok: seq![], len: 0, seen: 0 }
}

/// The message is decided: a wrong type, a length over `MAX_HS_BODY`, or the whole body seen.
pub open spec fn hs_decided(s: HsS, expect: u8) -> bool {
    (s.tok.len() >= 1 && s.tok[0] != expect) || (s.tok.len() >= 4 && (s.len > MAX_HS_BODY as nat
        || s.seen >= s.len))
}

pub open spec fn hs_step(s: HsS, b: u8, expect: u8) -> HsS {
    if hs_decided(s, expect) {
        s
    } else if s.tok.len() < 4 {
        let t = s.tok.push(b);
        HsS { tok: t, len: if t.len() == 4 { be(t.subrange(1, 4), 3) } else { 0 }, seen: 0 }
    } else {
        HsS { seen: s.seen + 1, ..s }
    }
}

pub open spec fn hs_run(s: HsS, q: Seq<u8>, expect: u8) -> HsS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        hs_step(hs_run(s, q.drop_last(), expect), q.last(), expect)
    }
}

/// The reading `rfc_next_message` gives: the whole message's length, `Ok(None)` while undecided, or the alert.
pub open spec fn hs_read(s: HsS, expect: u8) -> Result<Option<nat>, u64> {
    if s.tok.len() == 0 {
        Ok(None)
    } else if s.tok[0] != expect {
        Err(ALERT_UNEXPECTED_MESSAGE)
    } else if s.tok.len() < 4 {
        Ok(None)
    } else if s.len > MAX_HS_BODY as nat {
        Err(CRYPTO_BUFFER_EXCEEDED)
    } else if s.seen < s.len {
        Ok(None)
    } else {
        Ok(Some(4 + s.len))
    }
}

/// What `hs_run(hs_init(), q, e)` has established about `q`.
pub open spec fn hs_inv(s: HsS, q: Seq<u8>, e: u8) -> bool {
    if q.len() == 0 {
        s == hs_init()
    } else if q[0] != e {
        s == HsS { tok: seq![q[0]], len: 0, seen: 0 }
    } else if q.len() < 4 {
        s == HsS { tok: q, len: 0, seen: 0 }
    } else {
        let n = be(q.subrange(1, 4), 3);
        &&& s.tok == q.take(4)
        &&& s.len == n
        &&& s.seen == (if n > MAX_HS_BODY as nat {
            0
        } else if q.len() - 4 < n {
            (q.len() - 4) as nat
        } else {
            n
        })
    }
}

proof fn lemma_hs_step(s: HsS, p: Seq<u8>, b: u8, e: u8)
    requires
        hs_inv(s, p, e),
    ensures
        hs_inv(hs_step(s, b, e), p.push(b), e),
{
    let q = p.push(b);
    assert(q[0] == if p.len() == 0 { b } else { p[0] });
    if p.len() == 0 {
        assert(seq![b] =~= q);
    } else if p.len() < 4 && p[0] == e {
        if p.len() == 3 {
            assert(q.take(4) =~= q);
            assert(s.tok.push(b).subrange(1, 4) =~= q.subrange(1, 4));
        }
        assert(s.tok.push(b) =~= q);
    } else if p.len() >= 4 && p[0] == e {
        assert(q.take(4) =~= p.take(4));
        assert(q.subrange(1, 4) =~= p.subrange(1, 4));
    }
}

proof fn lemma_hs_inv(q: Seq<u8>, e: u8)
    ensures
        hs_inv(hs_run(hs_init(), q, e), q, e),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_hs_inv(q.drop_last(), e);
        lemma_hs_step(hs_run(hs_init(), q.drop_last(), e), q.drop_last(), q.last(), e);
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// P1's unit theorem: the machine's reading is `rfc_next_message`'s on the same bytes, the token holds at most 4
/// bytes, the count never passes the declared length, and the machine is decided exactly when the reading is.
pub proof fn theorem_hs_frame(q: Seq<u8>, e: u8)
    ensures
        hs_read(hs_run(hs_init(), q, e), e) == rfc_next_message(q, e),
        hs_run(hs_init(), q, e).tok.len() <= 4,
        hs_run(hs_init(), q, e).seen <= hs_run(hs_init(), q, e).len,
        hs_decided(hs_run(hs_init(), q, e), e) == !(rfc_next_message(q, e) == Ok::<Option<nat>, u64>(None)),
{
    lemma_hs_inv(q, e);
    if q.len() >= 4 && q[0] == e {
        assert(q.take(4)[0] == q[0]);
        assert(q.take(4).subrange(1, 4) =~= q.subrange(1, 4));
    }
}

/// Once decided, later bytes change neither the machine nor `rfc_next_message` (theorem_next_message_extend):
/// the exec step stops at the decision.
pub proof fn theorem_hs_decided_extend(q: Seq<u8>, r: Seq<u8>, e: u8)
    requires
        hs_decided(hs_run(hs_init(), q, e), e),
    ensures
        hs_run(hs_init(), q + r, e) == hs_run(hs_init(), q, e),
        rfc_next_message(q + r, e) == rfc_next_message(q, e),
    decreases r.len(),
{
    theorem_hs_frame(q, e);
    theorem_next_message_extend(q, r, e);
    if r.len() == 0 {
        assert(q + r =~= q);
    } else {
        theorem_hs_decided_extend(q, r.drop_last(), e);
        assert((q + r).drop_last() =~= q + r.drop_last());
    }
}

pub proof fn theorem_hs_run_concat(s: HsS, a: Seq<u8>, b: Seq<u8>, e: u8)
    ensures
        hs_run(hs_run(s, a, e), b, e) == hs_run(s, a + b, e),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_hs_run_concat(s, a, b.drop_last(), e);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// P2: Finished
// =============================================================================

/// The first 32 body bytes and the body bytes seen.
pub struct FinS {
    pub tok: Seq<u8>,
    pub n: nat,
}

pub open spec fn fin_init() -> FinS {
    FinS { tok: seq![], n: 0 }
}

pub open spec fn fin_step(s: FinS, b: u8) -> FinS {
    FinS { tok: if s.tok.len() < 32 { s.tok.push(b) } else { s.tok }, n: s.n + 1 }
}

pub open spec fn fin_run(s: FinS, q: Seq<u8>) -> FinS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        fin_step(fin_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn fin_result(s: FinS) -> Result<Seq<u8>, u64> {
    if s.n == 32 {
        Ok(s.tok)
    } else {
        Err(ALERT_DECODE_ERROR)
    }
}

proof fn lemma_fin_inv(q: Seq<u8>)
    ensures
        fin_run(fin_init(), q).n == q.len(),
        fin_run(fin_init(), q).tok == q.take(if q.len() < 32 { q.len() as int } else { 32 }),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_fin_inv(p);
        if p.len() < 32 {
            assert(p.take(p.len() as int).push(q.last()) =~= q.take(q.len() as int));
        } else {
            assert(p.take(32) =~= q.take(32));
        }
    }
}

/// P2's unit theorem: the machine's result is `rfc_finished`'s, keeping at most 32 bytes.
pub proof fn theorem_finished(body: Seq<u8>)
    ensures
        fin_result(fin_run(fin_init(), body)) == rfc_finished(body),
        fin_run(fin_init(), body).tok.len() <= 32,
{
    lemma_fin_inv(body);
    if body.len() == 32 {
        assert(body.take(32) =~= body);
    }
}

pub proof fn theorem_fin_run_concat(s: FinS, a: Seq<u8>, b: Seq<u8>)
    ensures
        fin_run(fin_run(s, a), b) == fin_run(s, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_fin_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

} // verus!
