//! 9b5 P8, the exec steps (F-H3 H3-2) of the request stream machine that holds no payload byte: one frame-header
//! byte into the token, an unknown payload skipped, a DATA payload passed on. Each step states its effect as `rest2`
//! before and after (`req_spec`). The call's output is `ReqOut`: at most one event of each kind, in the only order
//! they can occur.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use crate::codes::*;
use crate::frame::*;
use crate::head::*;
use crate::qpack::section::*;
use crate::req_spec::*;
use crate::request::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What one call returns: the head, the call's content (one chunk, never empty), the trailers, the end; each at
/// most once, in this order.
pub struct ReqOut {
    pub head: Option<SecRequest>,
    pub body: Option<CapVec<u8>>,
    pub trailers: Option<SecTrailers>,
    pub end: bool,
}

pub open spec fn head_ev(h: Option<SecRequest>) -> Seq<SpecReqEvent> {
    match h {
        Some(h) => seq![SpecReqEvent::Head(h.head())],
        None => Seq::empty(),
    }
}

pub open spec fn body_ev(b: Option<CapVec<u8>>) -> Seq<SpecReqEvent> {
    match b {
        Some(v) => seq![SpecReqEvent::BodyBytes(v@)],
        None => Seq::empty(),
    }
}

pub open spec fn tr_ev(t: Option<SecTrailers>) -> Seq<SpecReqEvent> {
    match t {
        Some(s) => seq![SpecReqEvent::Trailers(s@)],
        None => Seq::empty(),
    }
}

pub open spec fn end_ev(e: bool) -> Seq<SpecReqEvent> {
    if e {
        seq![SpecReqEvent::End]
    } else {
        Seq::empty()
    }
}

/// The pending content of a call: none, or at least one byte.
pub open spec fn pend(b: Option<CapVec<u8>>) -> Seq<u8> {
    match b {
        Some(v) => v@,
        None => Seq::empty(),
    }
}

impl ReqOut {
    pub open spec fn events(&self) -> Seq<SpecReqEvent> {
        head_ev(self.head) + body_ev(self.body) + tr_ev(self.trailers) + end_ev(self.end)
    }

    /// Every part is well formed and the content, when present, is not empty.
    pub open spec fn wf(&self) -> bool {
        &&& self.head matches Some(h) ==> h.wf()
        &&& self.body matches Some(v) ==> v.wf() && v@.len() > 0
        &&& self.trailers matches Some(s) ==> s.wf()
    }

    pub fn new() -> (r: ReqOut)
        ensures
            r.wf(),
            r.events() == Seq::<SpecReqEvent>::empty(),
            r.head is None && r.body is None && r.trailers is None && !r.end,
    {
        let r = ReqOut { head: None, body: None, trailers: None, end: false };
        assert(r.events() =~= Seq::<SpecReqEvent>::empty());
        r
    }
}

/// The accumulator before the content: the call's head pushed.
pub open spec fn acc_head(acc0: Seq<SpecReqEvent>, o: ReqOut) -> Seq<SpecReqEvent> {
    push_all(acc0, head_ev(o.head))
}

/// With nothing after the content, the call's accumulator is the head's with the pending content added.
pub proof fn lemma_acc_body(acc0: Seq<SpecReqEvent>, o: ReqOut)
    requires
        o.trailers is None,
        !o.end,
    ensures
        push_all(acc0, o.events()) == add_body(acc_head(acc0, o), pend(o.body)),
{
    let h = head_ev(o.head);
    match o.body {
        Some(v) => {
            assert(o.events() =~= h.push(SpecReqEvent::BodyBytes(v@)));
            lemma_push_all_push(acc0, h, SpecReqEvent::BodyBytes(v@));
        },
        None => {
            assert(o.events() =~= h);
        },
    }
}

/// An event pushed after the call's others (no end yet; trailers only once).
pub proof fn lemma_acc_push(acc0: Seq<SpecReqEvent>, o: ReqOut, o2: ReqOut, e: SpecReqEvent)
    requires
        !o.end,
        !(e is BodyBytes),
        o2.events() == o.events().push(e),
    ensures
        push_all(acc0, o2.events()) == push_all(acc0, o.events()).push(e),
{
    lemma_push_all_push(acc0, o.events(), e);
}

/// No byte is no frame header.
pub proof fn lemma_empty_header()
    ensures
        rfc_frame_header(Seq::empty()) is None,
{
    wire::varint::lemma_decode_len_bounds(Seq::empty());
}

/// `tok_step_b`: a byte that completes no frame header joins the token.
proof fn lemma_tok_more(t0: Seq<u8>, x: u8, ph: Phase, q: Seq<u8>, acc: Seq<SpecReqEvent>)
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Frames, q, ph, acc, t0 + (seq![x] + t), f) == rest2(
                SMode::Frames,
                Seq::empty(),
                ph,
                acc,
                t0.push(x) + t,
                f,
            ),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rest2(SMode::Frames, q, ph, acc, t0 + (seq![x] + t), f) == rest2(
            SMode::Frames,
            Seq::empty(),
            ph,
            acc,
            t0.push(x) + t,
            f,
        ) by {
        assert(t0 + (seq![x] + t) =~= t0.push(x) + t);
    }
}

/// `tok_step_b`: a byte that completes a frame header leaves what follows to `dispatch`.
#[verifier::spinoff_prover]
proof fn lemma_tok_header(t0: Seq<u8>, x: u8, ph: Phase, q: Seq<u8>, acc: Seq<SpecReqEvent>, ty: u64, len: u64)
    requires
        rfc_frame_header(t0.push(x)) == Some((t0.push(x).len(), ty, len)),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Frames, q, ph, acc, t0 + (seq![x] + t), f) == dispatch(ty, len, ph, acc, t, f),
        rfc_req_header_error(ph, ty, len) matches Some(e) ==> forall|t: Seq<u8>, f: bool| #[trigger]
            dispatch(ty, len, ph, acc, t, f) == (acc, Some(e)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rest2(SMode::Frames, q, ph, acc, t0 + (seq![x] + t), f) == dispatch(ty, len, ph, acc, t, f) by {
        assert(t0 + (seq![x] + t) =~= t0.push(x) + t);
        lemma_dispatch(t0.push(x), ph, acc, ty, len, t, f);
    }
}

/// The mode the payload of a frame allowed here is read in; an empty payload is over at once, but for HEADERS.
spec fn mode_for(ty: u64, len: u64) -> SMode {
    if ty == FRAME_DATA {
        if len == 0 {
            SMode::Frames
        } else {
            SMode::Data(len)
        }
    } else if ty == FRAME_HEADERS {
        SMode::Headers(len)
    } else if len == 0 {
        SMode::Frames
    } else {
        SMode::Unknown(len)
    }
}

/// `tok_step_b`: `dispatch` is that mode's reading.
#[verifier::spinoff_prover]
proof fn lemma_tok_mode(ty: u64, len: u64, ph: Phase, acc: Seq<SpecReqEvent>)
    requires
        rfc_req_header_error(ph, ty, len) is None,
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            dispatch(ty, len, ph, acc, t, f) == rest2(mode_for(ty, len), Seq::empty(), ph, acc, Seq::empty() + t, f),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        dispatch(ty, len, ph, acc, t, f) == rest2(mode_for(ty, len), Seq::empty(), ph, acc, Seq::empty() + t, f) by {
        assert(Seq::<u8>::empty() + t =~= t);
        if ty == FRAME_DATA && len == 0 {
            lemma_data_zero(t, ph, acc, f);
        } else if ty != FRAME_DATA && ty != FRAME_HEADERS && len == 0 {
            lemma_skip_zero(t, ph, acc, f);
        }
    }
}

/// One frame-header byte: on a complete header, the frame's error or the mode its payload is read in (`Headers(n)`
/// may be `Headers(0)`: an empty HEADERS payload, complete at once).
#[verifier::spinoff_prover]
pub fn tok_step_b(
    tok: &mut [u8; 16],
    tlen: &mut usize,
    x: u8,
    ph: &Phase,
    mode: &mut SMode,
    Ghost(q): Ghost<Seq<u8>>,
    Ghost(acc): Ghost<Seq<SpecReqEvent>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<(), ReqError>)
    requires
        *old(mode) is Frames,
        *old(tlen) <= 16,
        rfc_frame_header(old(tok)@.take(*old(tlen) as int)) is None,
        old(bud).n() >= c_fhdr(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        *final(tlen) <= 16,
        match r {
            Ok(()) => {
                &&& *final(mode) is Headers ==> *final(tlen) == 0 && !(*ph is Trailers)
                &&& !(*final(mode) is Headers) ==> mode_ok2(*final(mode), *ph, final(tok)@.take(*final(tlen) as int))
                &&& forall|t: Seq<u8>, f: bool| #[trigger]
                    rest2(SMode::Frames, q, *ph, acc, old(tok)@.take(*old(tlen) as int) + (seq![x] + t), f) == rest2(
                        *final(mode),
                        Seq::empty(),
                        *ph,
                        acc,
                        final(tok)@.take(*final(tlen) as int) + t,
                        f,
                    )
            },
            Err(e) => forall|t: Seq<u8>, f: bool| #[trigger]
                rest2(SMode::Frames, q, *ph, acc, old(tok)@.take(*old(tlen) as int) + (seq![x] + t), f) == (
                    acc,
                    Some(e),
                ),
        },
        r matches Err(e) ==> allowed_rest_err(SMode::Frames, q, *ph, acc, old(tok)@.take(*old(tlen) as int).push(x), e),
        old(bud).n() - final(bud).n() <= c_fhdr(),
{
    let ghost t0 = tok@.take(*tlen as int);
    proof {
        lemma_frame_header_bounds(t0);
    }
    let n = *tlen;
    tok[n] = x;
    *tlen = n + 1;
    let ghost t1 = tok@.take(*tlen as int);
    assert(t1 =~= t0.push(x));
    let s = slice_subrange(tok.as_slice(), 0, *tlen);
    assert(s@ =~= t1);
    match parse_frame_header_w_b(s, Tracked(bud)) {
        FrameHeader::Incomplete => {
            proof {
                lemma_frame_header_bounds(t1);
                lemma_tok_more(t0, x, *ph, q, acc);
            }
            Ok(())
        },
        FrameHeader::Complete { ty, len, .. } => {
            proof {
                lemma_tok_push(t0, x);
                lemma_tok_header(t0, x, *ph, q, acc, ty, len);
            }
            *tlen = 0;
            let ghost te = tok@.take(0);
            assert(te =~= Seq::<u8>::empty());
            match req_header_error(ph, ty, len) {
                Err(e) => {
                    proof {
                        assert forall|t: Seq<u8>, f: bool| #[trigger]
                            rest2(SMode::Frames, q, *ph, acc, t1 + t, f).1 == Some(e) by {
                            assert(t0 + (seq![x] + t) =~= t1 + t);
                            lemma_dispatch(t1, *ph, acc, ty, len, t, f);
                        }
                    }
                    Err(e)
                },
                Ok(()) => {
                    *mode = if ty == FRAME_DATA {
                        if len == 0 {
                            SMode::Frames
                        } else {
                            SMode::Data(len)
                        }
                    } else if ty == FRAME_HEADERS {
                        SMode::Headers(len)
                    } else if len == 0 {
                        SMode::Frames
                    } else {
                        SMode::Unknown(len)
                    };
                    proof {
                        lemma_tok_mode(ty, len, *ph, acc);
                        lemma_empty_header();
                    }
                    Ok(())
                },
            }
        },
    }
}

/// Skips the next bytes of an unknown payload: `k` bytes, all of `r` or the rest of the payload.
pub fn skip_step(r: &[u8], Ghost(ph): Ghost<Phase>, mode: &mut SMode, Ghost(q): Ghost<Seq<u8>>, Ghost(acc): Ghost<
    Seq<SpecReqEvent>,
>) -> (k: usize)
    requires
        mode_ok2(*old(mode), ph, Seq::empty()),
        *old(mode) is Unknown,
        r@.len() > 0,
    ensures
        0 < k <= r@.len(),
        mode_ok2(*final(mode), ph, Seq::empty()),
        *final(mode) is Frames || *final(mode) is Unknown,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(*old(mode), q, ph, acc, r@ + t, f) == rest2(*final(mode), q, ph, acc, r@.skip(k as int) + t, f),
{
    let n = match *mode {
        SMode::Unknown(n) => n,
        _ => 0,
    };
    let d: usize = if n < r.len() as u64 {
        n as usize
    } else {
        r.len()
    };
    *mode = if n == d as u64 {
        SMode::Frames
    } else {
        SMode::Unknown(n - d as u64)
    };
    proof {
        assert forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Unknown(n), q, ph, acc, r@ + t, f) == rest2(*mode, q, ph, acc, r@.skip(d as int) + t, f) by {
            lemma_skip_discard(r@, n, ph, acc, d as nat, t, f);
            if n == d as u64 {
                lemma_skip_zero(r@.skip(d as int) + t, ph, acc, f);
            }
        }
        lemma_empty_header();
    }
    d
}

/// The pending content has room for `n` more bytes.
pub open spec fn room(b: Option<CapVec<u8>>, n: nat) -> bool {
    match b {
        Some(v) => v.wf() && v@.len() > 0 && v@.len() + n <= v.cap(),
        None => true,
    }
}

/// What making the pending content still costs: one allocation of the `n` bytes left in the call and its zero-fill.
pub open spec fn credit(b: Option<CapVec<u8>>, n: nat) -> nat {
    if b is None {
        n + 1
    } else {
        0
    }
}

/// Passes on the next bytes of a DATA payload, or the bytes the content-length still allows and then
/// H3_MESSAGE_ERROR, into the call's one pending content, made at its first byte with room for the `r.len() + more`
/// bytes the call has not consumed.
pub fn data_step_b(
    r: &[u8],
    ph: &mut Phase,
    mode: &mut SMode,
    body: &mut Option<CapVec<u8>>,
    more: usize,
    Ghost(q): Ghost<Seq<u8>>,
    Ghost(acc): Ghost<Seq<SpecReqEvent>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (res: Result<usize, ReqError>)
    requires
        mode_ok2(*old(mode), *old(ph), Seq::empty()),
        *old(mode) is Data,
        r@.len() > 0,
        r@.len() + more <= usize::MAX,
        room(*old(body), (r@.len() + more) as nat),
        old(bud).n() >= r@.len() + credit(*old(body), (r@.len() + more) as nat),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() + (if res is Ok {
            credit(*final(body), (r@.len() - res->Ok_0 + more) as nat)
        } else {
            0
        }) <= old(bud).asked() + credit(*old(body), (r@.len() + more) as nat),
        room(*final(body), 0),
        *old(body) is Some ==> *final(body) is Some,
        res matches Err(e) ==> allowed_rest_err(*old(mode), q, *old(ph), add_body(acc, pend(*old(body))), r@, e),
        match res {
            Ok(k) => {
                &&& 0 < k <= r@.len()
                &&& mode_ok2(*final(mode), *final(ph), Seq::empty())
                &&& *final(mode) is Frames || *final(mode) is Data
                &&& *final(ph) is Body
                &&& room(*final(body), (r@.len() - k + more) as nat)
                &&& (old(bud).n() - final(bud).n()) + credit(*final(body), (r@.len() - k + more) as nat) <= k
                    + credit(*old(body), (r@.len() + more) as nat)
                &&& forall|t: Seq<u8>, f: bool| #[trigger]
                    rest2(*old(mode), q, *old(ph), add_body(acc, pend(*old(body))), r@ + t, f) == rest2(
                        *final(mode),
                        q,
                        *final(ph),
                        add_body(acc, pend(*final(body))),
                        r@.skip(k as int) + t,
                        f,
                    )
            },
            Err(e) => {
                &&& old(bud).n() - final(bud).n() <= r@.len() + credit(*old(body), (r@.len() + more) as nat)
                &&& forall|t: Seq<u8>, f: bool| #[trigger]
                    rest2(*old(mode), q, *old(ph), add_body(acc, pend(*old(body))), r@ + t, f) == (
                        add_body(acc, pend(*final(body))),
                        Some(e),
                    )
            },
        },
{
    let ghost ph0 = *ph;
    let ghost m0 = *mode;
    let ghost p0 = pend(*body);
    let ghost a0 = add_body(acc, p0);
    proof {
        lemma_ask_sizes();
    }
    let n = match *mode {
        SMode::Data(n) => n,
        _ => 0,
    };
    let d: usize = if n < r.len() as u64 {
        n as usize
    } else {
        r.len()
    };
    let over: Option<u64> = match *ph {
        Phase::Body { cl_left: Some(c) } => if d as u64 > c {
            Some(c)
        } else {
            None
        },
        _ => None,
    };
    // The bytes passed on: those the content-length still allows when the payload's exceed it.
    let c: usize = match over {
        Some(c) => c as usize,
        None => d,
    };
    if c > 0 {
        let mut cur: Option<CapVec<u8>> = None;
        core::mem::swap(&mut cur, body);
        let mut b = match cur {
            Some(b) => b,
            None => {
                // the allocation and its zero-fill (ruling R8), paid from `credit`
                CapVec::with_slots_b(r.len() + more, Tracked(bud))
            },
        };
        let Ghost(_w) = b.push_slice_b(slice_subrange(r, 0, c), Tracked(bud));
        *body = Some(b);
    }
    proof {
        assert(pend(*body) =~= p0 + r@.take(c as int));
        lemma_add_body_assoc(acc, p0, r@.take(c as int));
    }
    if over.is_some() {
        proof {
            assert forall|t: Seq<u8>, f: bool| #[trigger]
                rest2(m0, q, ph0, a0, r@ + t, f) == (
                    add_body(acc, pend(*body)),
                    Some(ReqError::Stream(H3_MESSAGE_ERROR)),
                ) by {
                lemma_data_over(r@, n, ph0, a0, t, f);
            }
        }
        return Err(ReqError::Stream(H3_MESSAGE_ERROR));
    }
    if let Phase::Body { cl_left: Some(c) } = *ph {
        *ph = Phase::Body { cl_left: Some(c - d as u64) };
    }
    *mode = if n == d as u64 {
        SMode::Frames
    } else {
        SMode::Data(n - d as u64)
    };
    proof {
        let a1 = add_body(acc, pend(*body));
        assert(*ph == sub_cl(ph0, d as u64));
        assert forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(m0, q, ph0, a0, r@ + t, f) == rest2(*mode, q, *ph, a1, r@.skip(d as int) + t, f) by {
            lemma_data_discard(r@, n, ph0, a0, d as nat, t, f);
            if n == d as u64 {
                lemma_data_zero(r@.skip(d as int) + t, *ph, a1, f);
            }
        }
        lemma_empty_header();
    }
    Ok(d)
}

} // verus!
