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

pub proof fn lemma_hs_inv(q: Seq<u8>, e: u8)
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

/// Rule 5: a handshake message's framing error is `rfc_next_message`'s (RFC 8446 §4: a message of another type is
/// unexpected_message; RFC 9000 §7.5 / RFC 9001 §4.1.3: a length over the buffer limit is crypto_buffer_exceeded).
pub open spec fn allowed_frame_err(q: Seq<u8>, ty: u8, e: u64) -> bool {
    rfc_next_message(q, ty) == Err::<Option<nat>, u64>(e)
}

/// `allowed_frame_err` is not vacuous: a lone byte of the expected type is no error at all, and a wrong type is
/// unexpected_message only.
proof fn lemma_allowed_frame_err_rejects(ty: u8, x: u8, e: u64)
    requires
        x != ty,
        e != ALERT_UNEXPECTED_MESSAGE,
    ensures
        !allowed_frame_err(seq![ty], ty, e),
        !allowed_frame_err(seq![x], ty, e),
        allowed_frame_err(seq![x], ty, ALERT_UNEXPECTED_MESSAGE),
{
}

/// Rule 5: a Finished body's error is `rfc_finished`'s (RFC 8446 §4.4.4: verify_data is exactly the hash length,
/// 32 bytes for SHA-256; any other length is decode_error).
pub open spec fn allowed_fin_err(body: Seq<u8>, e: u64) -> bool {
    rfc_finished(body) == Err::<Seq<u8>, u64>(e)
}

/// `allowed_fin_err` is not vacuous: a 32-byte body is no error.
proof fn lemma_allowed_fin_err_rejects(body: Seq<u8>, e: u64)
    requires
        body.len() == 32,
    ensures
        !allowed_fin_err(body, e),
{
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

/// An undecided machine over `q`: whether the header is whole, the body bytes seen, and that no message is framed.
pub proof fn lemma_fr_open(q: Seq<u8>, e: u8)
    requires
        !hs_decided(hs_run(hs_init(), q, e), e),
    ensures
        ({
            let s = hs_run(hs_init(), q, e);
            &&& (s.tok.len() >= 4) == (q.len() >= 4)
            &&& s.tok.len() <= 4
            &&& q.len() >= 4 ==> s.seen == q.len() - 4 && s.seen < s.len && s.len <= MAX_HS_BODY as nat
            &&& q.len() < 4 ==> s.seen == 0
            &&& rfc_next_message(q, e) == Ok::<Option<nat>, u64>(None)
        }),
{
    lemma_hs_inv(q, e);
    theorem_hs_frame(q, e);
}

/// The byte that decides the machine ends the message or refuses it: a framed message is all of `q.push(b)`.
pub proof fn lemma_fr_close(q: Seq<u8>, b: u8, e: u8)
    requires
        !hs_decided(hs_run(hs_init(), q, e), e),
        hs_decided(hs_run(hs_init(), q.push(b), e), e),
    ensures
        rfc_next_message(q.push(b), e) != Ok::<Option<nat>, u64>(None),
        rfc_next_message(q.push(b), e) matches Ok(Some(n)) ==> n == q.push(b).len(),
        hs_read(hs_run(hs_init(), q.push(b), e), e) == rfc_next_message(q.push(b), e),
{
    lemma_fr_open(q, e);
    theorem_hs_frame(q.push(b), e);
    lemma_hs_inv(q.push(b), e);
    if q.len() >= 4 {
        assert(q.push(b).subrange(1, 4) =~= q.subrange(1, 4));
        assert(q.push(b)[0] == q[0]);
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

pub proof fn lemma_fin_inv(q: Seq<u8>)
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

// =============================================================================
// Exec (9b5 Task 14, fill TLS-1): one byte per step, O(1), no loop
// =============================================================================

/// P1's exec machine: the header token, the body length once the token is whole, the body bytes seen.
pub struct Framer {
    tok: [u8; 4],
    ntok: u8,
    len: u32,
    seen: u32,
}

impl View for Framer {
    type V = HsS;

    closed spec fn view(&self) -> HsS {
        HsS { tok: self.tok@.take(self.ntok as int), len: self.len as nat, seen: self.seen as nat }
    }
}

impl Framer {
    pub closed spec fn wf(&self) -> bool {
        &&& self.ntok <= 4
        &&& self.ntok < 4 ==> self.len == 0 && self.seen == 0
        &&& self.ntok == 4 ==> self.len as nat == be(self.tok@.subrange(1, 4), 3)
        &&& self.seen <= self.len
    }

    pub fn new() -> (r: Framer)
        ensures
            r.wf(),
            r@ == hs_init(),
    {
        let r = Framer { tok: [0u8; 4], ntok: 0, len: 0, seen: 0 };
        assert(r@.tok =~= Seq::<u8>::empty());
        r
    }

    /// `hs_decided`.
    pub fn decided(&self, expect: u8) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == hs_decided(self@, expect),
    {
        (self.ntok >= 1 && self.tok[0] != expect) || (self.ntok == 4 && (self.len as usize > MAX_HS_BODY
            || self.seen >= self.len))
    }

    /// `hs_read` of a decided machine: the alert, or the whole message's length.
    pub fn read(&self, expect: u8) -> (r: Result<usize, u64>)
        requires
            self.wf(),
            hs_decided(self@, expect),
        ensures
            match hs_read(self@, expect) {
                Ok(Some(n)) => r == Ok::<usize, u64>(n as usize),
                Err(e) => r == Err::<usize, u64>(e),
                Ok(None) => false,
            },
            forall|q: Seq<u8>|
                self@ == hs_run(hs_init(), q, expect) ==> (r matches Err(e) ==> allowed_frame_err(q, expect, e)),
    {
        let r = if self.tok[0] != expect {
            Err(ALERT_UNEXPECTED_MESSAGE)
        } else if self.len as usize > MAX_HS_BODY {
            Err(CRYPTO_BUFFER_EXCEEDED)
        } else {
            Ok(4 + self.len as usize)
        };
        proof {
            assert forall|q: Seq<u8>| self@ == hs_run(hs_init(), q, expect) implies (r matches Err(e)
                ==> allowed_frame_err(q, expect, e)) by {
                theorem_hs_frame(q, expect);
            }
        }
        r
    }

    /// Whether `b`, stepped next, is a body byte (the token is whole and the machine undecided).
    pub fn in_body(&self, expect: u8) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.tok.len() >= 4 && !hs_decided(self@, expect)),
    {
        self.ntok == 4 && !self.decided(expect)
    }

    /// `hs_step`.
    pub fn step(&mut self, b: u8, expect: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == hs_step(old(self)@, b, expect),
    {
        if self.decided(expect) {
            return;
        }
        if self.ntok < 4 {
            let ghost t0 = self@.tok;
            self.tok[self.ntok as usize] = b;
            self.ntok = self.ntok + 1;
            assert(self@.tok =~= t0.push(b));
            if self.ntok == 4 {
                self.len = self.tok[1] as u32 * 65536 + self.tok[2] as u32 * 256 + self.tok[3] as u32;
                proof {
                    let h = self.tok@.subrange(1, 4);
                    assert(h[0] == self.tok[1] && h[1] == self.tok[2] && h[2] == self.tok[3]);
                    assert(self@.tok.subrange(1, 4) =~= h);
                }
            }
        } else {
            self.seen = self.seen + 1;
        }
    }
}

/// P2's exec machine: the first 32 body bytes and the count.
pub struct FinTok {
    tok: [u8; 32],
    n: u32,
}

impl View for FinTok {
    type V = FinS;

    closed spec fn view(&self) -> FinS {
        FinS { tok: self.tok@.take(if self.n < 32 { self.n as int } else { 32 }), n: self.n as nat }
    }
}

impl FinTok {
    pub closed spec fn wf(&self) -> bool {
        self.n <= 0x1_0000
    }

    pub fn new() -> (r: FinTok)
        ensures
            r.wf(),
            r@ == fin_init(),
    {
        let r = FinTok { tok: [0u8; 32], n: 0 };
        assert(r@.tok =~= Seq::<u8>::empty());
        r
    }

    /// `fin_step`, for a machine that has seen fewer than `MAX_HS_BODY` bytes (a framed body is at most that).
    pub fn step(&mut self, b: u8)
        requires
            old(self).wf(),
            old(self)@.n < MAX_HS_BODY,
        ensures
            final(self).wf(),
            final(self)@ == fin_step(old(self)@, b),
    {
        let ghost s0 = self@;
        assert(MAX_HS_BODY == 0x1_0000) by (compute);
        if self.n < 32 {
            self.tok[self.n as usize] = b;
            assert(self.tok@.take(self.n + 1) =~= s0.tok.push(b));
        } else {
            assert(self.tok@.take(32) =~= s0.tok);
        }
        self.n = self.n + 1;
    }

    /// `fin_result`: the verify_data, or decode_error.
    pub fn result(&self) -> (r: Result<[u8; 32], u64>)
        requires
            self.wf(),
        ensures
            match fin_result(self@) {
                Ok(v) => r matches Ok(a) && a@ == v,
                Err(e) => r == Err::<[u8; 32], u64>(e),
            },
            forall|q: Seq<u8>| self@ == fin_run(fin_init(), q) ==> (r matches Err(e) ==> allowed_fin_err(q, e)),
    {
        let r = if self.n == 32 {
            assert(self.tok@.take(32) =~= self.tok@);
            Ok(self.tok)
        } else {
            Err(ALERT_DECODE_ERROR)
        };
        proof {
            assert forall|q: Seq<u8>| self@ == fin_run(fin_init(), q) implies (r matches Err(e) ==> allowed_fin_err(
                q,
                e,
            )) by {
                theorem_finished(q);
            }
        }
        r
    }
}

} // verus!
