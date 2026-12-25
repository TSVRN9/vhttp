//! 9b5 P8 (F-H3 H3-2): the request stream machine that holds no payload byte. A frame header is fed one byte at a
//! time into a 16-byte token; DATA content goes out as one chunk per call; an unknown payload is counted past; a
//! HEADERS payload is fed to a field-section decoder as it arrives (`HeadDec`: the QPACK section machine with the
//! request fold and the merged-header index, `head_dec`). Every call costs `c_rq_byte()` per byte and `c_rq_call()`:
//! no amortization, no buffered frame, no output-sensitive term (the head and the trailers go out lazily, `SecRequest`
//! and `SecTrailers`). The result is `rfc_request_stream` of everything received, exactly as `RequestStream` (9b5).
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, sized};
use crate::codes::*;
use crate::frame::*;
use crate::head::*;
use crate::qpack::section::*;
use crate::req_spec::*;
use crate::req_steps::*;
use crate::request::*;
use byteq::budget::{tick, Budget};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// =============================================================================
// Costs
// =============================================================================

/// A HEADERS payload byte: the section machine's byte, a line's fold and index pushes (at most one line per byte).
pub open spec fn c_hd_byte() -> nat {
    0xA0
}

/// A decoder call: one chunk opened per store and the index's per-run openings.
pub open spec fn c_hd_call() -> nat {
    0x700
}

/// A finished request head: the section's move out of the decoder, the fold's decision, and on refusal both drops.
pub open spec fn c_head_done() -> nat {
    0x400
}

/// A finished trailer section: the section's move, and on refusal its drop and the index's.
pub open spec fn c_tr_done() -> nat {
    0x400
}

/// Dropping a decoder mid-payload.
pub open spec fn c_hd_drop() -> nat {
    0x400
}

/// A decoder's memory: the section under construction and the index.
pub open spec fn hd_bytes_max() -> nat {
    head_bytes_max()
}

/// The field-section decoder a request stream feeds a HEADERS payload to, as it arrives (implemented by
/// `head_dec::HdrDec`). `q()`: the payload bytes so far.
pub trait HeadDec: Sized {
    spec fn wf(&self) -> bool;

    spec fn q(&self) -> Seq<u8>;

    spec fn bytes(&self) -> nat;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.bytes() <= hd_bytes_max(),
    ;

    /// No allocation.
    fn new() -> (r: Self)
        ensures
            r.wf(),
            r.q() == Seq::<u8>::empty(),
            r.bytes() == 0,
    ;

    fn feed_b(&mut self, c: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_hd_byte() * c@.len() + c_hd_call(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self).wf(),
            final(self).q() == old(self).q() + c@,
            old(bud).n() - final(bud).n() <= c_hd_byte() * c@.len() + c_hd_call(),
    ;

    /// The complete payload as a request's header section.
    fn head_b(self, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(SecRequest, Option<u64>), ReqError>)
        requires
            self.wf(),
            old(bud).n() >= c_head_done(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            match r {
                Ok((h, cl)) => h.wf() && rfc_headers(Phase::AwaitHeaders, self.q()) == Ok::<
                    (SpecReqEvent, Phase),
                    ReqError,
                >((SpecReqEvent::Head(h.head()), Phase::Body { cl_left: cl })),
                Err(e) => allowed_hdr_err(Phase::AwaitHeaders, self.q(), e),
            },
            old(bud).n() - final(bud).n() <= c_head_done(),
    ;

    /// The complete payload as a trailer section.
    fn trailers_b(self, cl: Option<u64>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<SecTrailers, ReqError>)
        requires
            self.wf(),
            old(bud).n() >= c_tr_done(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            match r {
                Ok(s) => s.wf() && rfc_headers(Phase::Body { cl_left: cl }, self.q()) == Ok::<
                    (SpecReqEvent, Phase),
                    ReqError,
                >((SpecReqEvent::Trailers(s@), Phase::Trailers { cl_left: cl })),
                Err(e) => allowed_hdr_err(Phase::Body { cl_left: cl }, self.q(), e),
            },
            old(bud).n() - final(bud).n() <= c_tr_done(),
    ;

    fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            self.wf(),
            old(bud).n() >= c_hd_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_hd_drop(),
    ;
}

/// A step's bytes: the step itself and its share of the loop.
pub open spec fn c_ub() -> nat {
    c_hd_byte() + 1
}

/// What the HEADERS frames still possible in phase `ph` may cost in one call: at most one decoder call and one
/// completion each.
pub open spec fn reserve(ph: Phase) -> nat {
    match ph {
        Phase::AwaitHeaders => 2 * c_hd_call() + c_head_done() + c_tr_done(),
        Phase::Body { .. } => c_hd_call() + c_tr_done(),
        Phase::Trailers { .. } => 0,
    }
}

/// A completed HEADERS payload in phase `ph`.
pub open spec fn c_done(ph: Phase) -> nat {
    if ph is AwaitHeaders {
        c_head_done()
    } else {
        c_tr_done()
    }
}

/// Per byte of a call.
pub open spec fn c_rq_byte() -> nat {
    c_ub() + 1
}

/// Per call.
pub open spec fn c_rq_call() -> nat {
    reserve(Phase::AwaitHeaders) + c_hd_drop() + 1
}

// =============================================================================
// The machine
// =============================================================================

pub struct ReqStream<H> {
    ph: Phase,
    mode: SMode,
    /// A frame header's first bytes (`tlen` of them; at most 15 while incomplete).
    tok: [u8; 16],
    tlen: usize,
    /// The decoder, exactly while a HEADERS payload is being read.
    hd: Option<H>,
    done: bool,
    all: Ghost<Seq<u8>>,
    acc: Ghost<Seq<SpecReqEvent>>,
}

/// The state's shape, an empty HEADERS payload (`Headers(0)`, complete at once) included.
pub open spec fn mode_ok3(m: SMode, ph: Phase, tok: Seq<u8>) -> bool {
    match m {
        SMode::Headers(_) => tok.len() == 0 && !(ph is Trailers),
        _ => mode_ok2(m, ph, tok),
    }
}

/// The token's bytes.
pub open spec fn tokv(tok: [u8; 16], tlen: usize) -> Seq<u8> {
    tok@.take(tlen as int)
}

impl<H: HeadDec> ReqStream<H> {
    /// The HEADERS payload so far.
    spec fn q(&self) -> Seq<u8> {
        match self.hd {
            Some(h) => h.q(),
            None => Seq::empty(),
        }
    }

    /// Every byte received.
    pub closed spec fn all(&self) -> Seq<u8> {
        self.all@
    }

    /// Every event returned, content concatenated.
    pub closed spec fn emitted(&self) -> Seq<SpecReqEvent> {
        self.acc@
    }

    /// The stream ended (FIN) or failed: no more calls.
    pub closed spec fn done(&self) -> bool {
        self.done
    }

    /// The stream is past its trailers (or done): no HEADERS payload can be read any more, so it holds no decoder
    /// (`lemma_wf`). A connection holds a delivered trailer section only beside such a stream.
    pub closed spec fn in_trailers(&self) -> bool {
        self.done || self.ph is Trailers
    }

    /// The memory the stream holds beyond its fixed size.
    pub closed spec fn bytes(&self) -> nat {
        match self.hd {
            Some(h) => h.bytes(),
            None => 0,
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.tlen <= 16
        &&& self.done ==> self.hd is None
        &&& !self.done ==> {
            &&& mode_ok2(self.mode, self.ph, tokv(self.tok, self.tlen))
            &&& (self.mode is Headers) == (self.hd is Some)
            &&& (self.hd matches Some(h) ==> h.wf())
            &&& split2(self.all@, self.acc@, self.mode, self.q(), self.ph, tokv(self.tok, self.tlen))
        }
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.bytes() <= hd_bytes_max(),
            self.done() ==> self.bytes() == 0,
            self.in_trailers() ==> self.bytes() == 0,
    {
        if let Some(h) = self.hd {
            H::lemma_wf(&h);
        }
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            !r.done(),
            r.all() == Seq::<u8>::empty(),
            r.emitted() == Seq::<SpecReqEvent>::empty(),
            r.bytes() == 0,
    {
        let r = ReqStream {
            ph: Phase::AwaitHeaders,
            mode: SMode::Frames,
            tok: [0u8; 16],
            tlen: 0,
            hd: None,
            done: false,
            all: Ghost(Seq::empty()),
            acc: Ghost(Seq::empty()),
        };
        proof {
            let e = tokv(r.tok, r.tlen);
            assert(e =~= Seq::<u8>::empty());
            lemma_empty_header();
            assert forall|t: Seq<u8>, f: bool| #[trigger]
                rfc_request_stream(Seq::<u8>::empty() + t, f) == rest2(
                    SMode::Frames,
                    Seq::empty(),
                    Phase::AwaitHeaders,
                    Seq::empty(),
                    e + t,
                    f,
                ) by {
                assert(Seq::<u8>::empty() + t =~= t);
                assert(e + t =~= t);
            }
        }
        r
    }

    pub fn is_done(&self) -> (r: bool)
        ensures
            r == self.done(),
    {
        self.done
    }

    /// Drops the stream, its decoder included. O(1).
    pub fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            self.wf(),
            old(bud).n() >= c_hd_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_hd_drop(),
    {
        match self.hd {
            Some(h) => h.discard(Tracked(bud)),
            None => {},
        }
    }
}

/// Inside a call on `data`, after its first `j` bytes, with output `o`: the stream from the next byte on is the spec
/// of everything received so far followed by the rest of `data` and anything after.
#[verifier::opaque]
spec fn at<H: HeadDec>(
    s: ReqStream<H>,
    o: ReqOut,
    acc0: Seq<SpecReqEvent>,
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
) -> bool {
    &&& 0 <= j <= data.len()
    &&& !s.done
    &&& s.tlen <= 16
    &&& mode_ok3(s.mode, s.ph, tokv(s.tok, s.tlen))
    &&& (s.mode is Headers) == (s.hd is Some)
    &&& (s.hd matches Some(h) ==> h.wf())
    &&& o.wf()
    &&& !o.end
    &&& s.ph is AwaitHeaders ==> o.head is None && o.body is None && o.trailers is None
    &&& s.ph is Body ==> o.trailers is None
    &&& room(o.body, (data.len() - j) as nat)
    &&& forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == rest2(
            s.mode,
            s.q(),
            s.ph,
            push_all(acc0, o.events()),
            tokv(s.tok, s.tlen) + (data.skip(j) + t),
            f,
        )
}

/// No empty HEADERS payload left to complete.
pub open spec fn settled(m: SMode) -> bool {
    !(m matches SMode::Headers(n) && n == 0)
}

/// What the rest of a call may still cost: its bytes, the content's allocation, and the HEADERS frames to come.
pub open spec fn need(ph: Phase, o: ReqOut, d: nat, j: nat) -> nat {
    c_ub() * (d - j) as nat + credit(o.body, (d - j) as nat) + if j < d {
        reserve(ph)
    } else {
        0
    }
}

/// The bytes a call may still ask for at byte `j` of `d`: what the decoders of the HEADERS frames still possible may come to hold,
/// less what the one at work holds, and the call's content.
spec fn may_ask<H: HeadDec>(s: ReqStream<H>, o: ReqOut, d: nat, j: nat) -> int {
    (match s.ph {
        Phase::AwaitHeaders => 2 * hd_bytes_max(),
        Phase::Body { .. } => hd_bytes_max(),
        Phase::Trailers { .. } => 0,
    }) - s.bytes() + credit(o.body, (d - j) as nat)
}

proof fn lemma_may_ask<H: HeadDec>(s: ReqStream<H>, o: ReqOut, acc0: Seq<SpecReqEvent>, all0: Seq<u8>, data: Seq<u8>, j: int)
    requires
        at(s, o, acc0, all0, data, j),
    ensures
        0 <= may_ask(s, o, data.len(), j as nat),
        s.hd matches Some(h) ==> h.bytes() <= hd_bytes_max(),
{
    reveal(at);
    if let Some(h) = s.hd {
        H::lemma_wf(&h);
    }
}

/// A failed call: every continuation of the bytes reports `e` after the call's events.
spec fn failed<H: HeadDec>(
    s: ReqStream<H>,
    o: ReqOut,
    acc0: Seq<SpecReqEvent>,
    all0: Seq<u8>,
    data: Seq<u8>,
    e: ReqError,
) -> bool {
    &&& o.wf()
    &&& !o.end
    &&& !s.done
    &&& s.tlen <= 16
    &&& (s.hd matches Some(h) ==> h.wf())
    &&& forall|f: bool| #[trigger]
        rfc_request_stream(all0 + data, f) == (push_all(acc0, o.events()), Some(e))
}

/// A step's outcome: the bytes it consumed (at least one), or the error.
spec fn stepped<H: HeadDec>(
    s0: ReqStream<H>,
    o0: ReqOut,
    s1: ReqStream<H>,
    o1: ReqOut,
    acc0: Seq<SpecReqEvent>,
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    r: Result<usize, ReqError>,
    spent: int,
) -> bool {
    match r {
        Ok(j1) => {
            &&& j < j1 <= data.len()
            &&& at(s1, o1, acc0, all0, data, j1 as int)
            &&& settled(s1.mode)
            &&& spent + need(s1.ph, o1, data.len(), j1 as nat) <= need(s0.ph, o0, data.len(), j as nat)
        },
        Err(e) => {
            &&& failed(s1, o1, acc0, all0, data, e)
            &&& spent <= need(s0.ph, o0, data.len(), j as nat)
        },
    }
}

proof fn lemma_skip_split(data: Seq<u8>, j: int, k: int, t: Seq<u8>)
    requires
        0 <= j <= j + k <= data.len(),
    ensures
        data.skip(j) + t == data.subrange(j, j + k) + (data.skip(j + k) + t),
        data.skip(j).skip(k) + t == data.skip(j + k) + t,
{
    assert(data.skip(j) + t =~= data.subrange(j, j + k) + (data.skip(j + k) + t));
    assert(data.skip(j).skip(k) =~= data.skip(j + k));
}

/// The state `Headers(0)` (a complete payload `q`) before the rest of `data`: decided by `rfc_headers`.
proof fn lemma_done_split(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    a: Seq<SpecReqEvent>,
    q: Seq<u8>,
    ph: Phase,
    tk: Seq<u8>,
)
    requires
        tk.len() == 0,
        0 <= j <= data.len(),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(SMode::Headers(0), q, ph, a, tk + (data.skip(j) + t), f),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == match rfc_headers(ph, q) {
                Err(e) => (a, Some(e)),
                Ok((ev, ph2)) => rfc_req(data.skip(j) + t, ph2, a.push(ev), f),
            },
{
    hide(rfc_headers);
    hide(rfc_req);
    hide(rfc_request_stream);
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == match rfc_headers(ph, q) {
            Err(e) => (a, Some(e)),
            Ok((ev, ph2)) => rfc_req(data.skip(j) + t, ph2, a.push(ev), f),
        } by {
        assert(tk + (data.skip(j) + t) =~= data.skip(j) + t);
        lemma_hdr_done(q, ph, a, data.skip(j) + t, f);
    }
}

/// A HEADERS payload accepted: the stream goes on in frames, after the new event.
proof fn lemma_done_ok(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    a: Seq<SpecReqEvent>,
    q: Seq<u8>,
    ph: Phase,
    ev: SpecReqEvent,
    ph2: Phase,
    a2: Seq<SpecReqEvent>,
    tk: Seq<u8>,
)
    requires
        rfc_headers(ph, q) == Ok::<(SpecReqEvent, Phase), ReqError>((ev, ph2)),
        a2 == a.push(ev),
        tk.len() == 0,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == match rfc_headers(ph, q) {
                Err(e) => (a, Some(e)),
                Ok((ev, ph2)) => rfc_req(data.skip(j) + t, ph2, a.push(ev), f),
            },
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(
                SMode::Frames,
                Seq::empty(),
                ph2,
                a2,
                tk + (data.skip(j) + t),
                f,
            ),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == rest2(SMode::Frames, Seq::empty(), ph2, a2, tk + (data.skip(j) + t), f) by {
        assert(tk + (data.skip(j) + t) =~= data.skip(j) + t);
    }
}

/// A HEADERS payload refused: the error, whatever follows.
proof fn lemma_done_err(all0: Seq<u8>, data: Seq<u8>, j: int, a: Seq<SpecReqEvent>, q: Seq<u8>, ph: Phase, e: ReqError)
    requires
        rfc_headers(ph, q) == Err::<(SpecReqEvent, Phase), ReqError>(e),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == match rfc_headers(ph, q) {
                Err(e) => (a, Some(e)),
                Ok((ev, ph2)) => rfc_req(data.skip(j) + t, ph2, a.push(ev), f),
            },
    ensures
        forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a, Some(e)),
{
    assert forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a, Some(e)) by {
        assert(all0 + data + Seq::<u8>::empty() =~= all0 + data);
        assert(rfc_request_stream(all0 + data + Seq::<u8>::empty(), f) == (a, Some(e)));
    }
}

impl<H: HeadDec> ReqStream<H> {
    /// The complete HEADERS payload (`Headers(0)`): the head or the trailers, or the error.
    fn complete_b(
        &mut self,
        data: &[u8],
        j: usize,
        out: &mut ReqOut,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<usize, ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data@, j as int),
            old(self).mode == SMode::Headers(0),
            old(bud).n() >= c_done(old(self).ph),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + (match r {
                Ok(j1) => may_ask(*final(self), *final(out), data@.len(), j1 as nat),
                Err(_) => 0,
            }) <= old(bud).asked() + may_ask(*old(self), *old(out), data@.len(), j as nat),
            final(bud).asked() <= old(bud).asked(),
            match r {
                Ok(j1) => {
                    &&& j1 == j
                    &&& at(*final(self), *final(out), acc0, all0, data@, j as int)
                    &&& settled(final(self).mode)
                    &&& old(self).ph is AwaitHeaders ==> final(self).ph is Body
                    &&& old(self).ph is Body ==> final(self).ph is Trailers
                    &&& final(out).body == old(out).body
                },
                Err(e) => failed(*final(self), *final(out), acc0, all0, data@, e),
            },
            !(old(self).ph is Trailers),
            r matches Err(e) ==> allowed_req_err(all0 + data@, true, e) && allowed_req_err(all0 + data@, false, e),
            old(bud).n() - final(bud).n() <= c_done(old(self).ph),
    {
        reveal(at);
        proof {
            lemma_may_ask(*self, *out, acc0, all0, data@, j as int);
        }
        let ghost a = push_all(acc0, out.events());
        let ghost q = self.q();
        let ghost ph0 = self.ph;
        let ghost tk = tokv(self.tok, self.tlen);
        proof {
            lemma_done_split(all0, data@, j as int, a, q, ph0, tk);
            lemma_empty_header();
        }
        let mut cur: Option<H> = None;
        core::mem::swap(&mut cur, &mut self.hd);
        let h = match cur {
            Some(h) => h,
            None => {
                proof {
                    assert(false);
                }
                return Err(ReqError::Connection(H3_INTERNAL_ERROR));
            },
        };
        self.mode = SMode::Frames;
        match self.ph {
            Phase::AwaitHeaders => match h.head_b(Tracked(bud)) {
                Ok((req, cl)) => {
                    let ghost o0 = *out;
                    out.head = Some(req);
                    self.ph = Phase::Body { cl_left: cl };
                    proof {
                        let ev = SpecReqEvent::Head(req.head());
                        assert(o0.events() =~= Seq::<SpecReqEvent>::empty());
                        assert(out.events() =~= o0.events().push(ev));
                        lemma_acc_push(acc0, o0, *out, ev);
                        lemma_done_ok(all0, data@, j as int, a, q, ph0, ev, self.ph, push_all(acc0, out.events()), tk);
                    }
                    Ok(j)
                },
                Err(e) => {
                    proof {
                        lemma_done_err(all0, data@, j as int, a, q, ph0, e);
                    }
                    Err(e)
                },
            },
            Phase::Body { cl_left } => match h.trailers_b(cl_left, Tracked(bud)) {
                Ok(sec) => {
                    let ghost o0 = *out;
                    out.trailers = Some(sec);
                    self.ph = Phase::Trailers { cl_left };
                    proof {
                        let ev = SpecReqEvent::Trailers(sec@);
                        assert(out.events() =~= o0.events().push(ev));
                        lemma_acc_push(acc0, o0, *out, ev);
                        lemma_done_ok(all0, data@, j as int, a, q, ph0, ev, self.ph, push_all(acc0, out.events()), tk);
                    }
                    Ok(j)
                },
                Err(e) => {
                    proof {
                        lemma_done_err(all0, data@, j as int, a, q, ph0, e);
                    }
                    Err(e)
                },
            },
            Phase::Trailers { .. } => {
                proof {
                    assert(false);
                }
                h.discard(Tracked(bud));
                Err(ReqError::Connection(H3_INTERNAL_ERROR))
            },
        }
    }
}


/// Composing a token byte's step into the call's split.
proof fn lemma_compose_tok(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    m0: SMode,
    q0: Seq<u8>,
    ph: Phase,
    a: Seq<SpecReqEvent>,
    t0: Seq<u8>,
    m1: SMode,
    t1: Seq<u8>,
)
    requires
        0 <= j < data.len(),
        m0 is Frames,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m0, q0, ph, a, t0 + (data.skip(j) + t), f),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Frames, q0, ph, a, t0 + (seq![data[j]] + t), f) == rest2(m1, Seq::empty(), ph, a, t1 + t, f),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m1, Seq::empty(), ph, a, t1 + (data.skip(j + 1) + t), f),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == rest2(m1, Seq::empty(), ph, a, t1 + (data.skip(j + 1) + t), f) by {
        let u = data.skip(j + 1) + t;
        assert(data.skip(j) + t =~= seq![data[j]] + u);
        assert(rest2(SMode::Frames, q0, ph, a, t0 + (seq![data[j]] + u), f) == rest2(m1, Seq::empty(), ph, a, t1 + u, f));
    }
}

/// A token byte's error, whatever follows.
proof fn lemma_compose_tok_err(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    q0: Seq<u8>,
    ph: Phase,
    a: Seq<SpecReqEvent>,
    t0: Seq<u8>,
    e: ReqError,
)
    requires
        0 <= j < data.len(),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(SMode::Frames, q0, ph, a, t0 + (data.skip(j) + t), f),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Frames, q0, ph, a, t0 + (seq![data[j]] + t), f) == (a, Some(e)),
    ensures
        forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a, Some(e)),
{
    assert forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a, Some(e)) by {
        let u = data.skip(j + 1);
        assert(data.skip(j) + Seq::<u8>::empty() =~= seq![data[j]] + u);
        assert(all0 + data + Seq::<u8>::empty() =~= all0 + data);
        assert(rest2(SMode::Frames, q0, ph, a, t0 + (seq![data[j]] + u), f) == (a, Some(e)));
    }
}

/// Composing a payload step (on the rest of `data`, consuming `k` bytes) into the call's split.
proof fn lemma_compose_pay(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    k: int,
    m0: SMode,
    q0: Seq<u8>,
    ph0: Phase,
    a0: Seq<SpecReqEvent>,
    t0: Seq<u8>,
    m1: SMode,
    q1: Seq<u8>,
    ph1: Phase,
    a1: Seq<SpecReqEvent>,
    t1: Seq<u8>,
)
    requires
        0 <= j <= j + k <= data.len(),
        t0.len() == 0,
        t1.len() == 0,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m0, q0, ph0, a0, t0 + (data.skip(j) + t), f),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(m0, q0, ph0, a0, data.skip(j) + t, f) == rest2(m1, q1, ph1, a1, data.skip(j).skip(k) + t, f),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m1, q1, ph1, a1, t1 + (data.skip(j + k) + t), f),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == rest2(m1, q1, ph1, a1, t1 + (data.skip(j + k) + t), f) by {
        assert(t0 + (data.skip(j) + t) =~= data.skip(j) + t);
        assert(t1 + (data.skip(j + k) + t) =~= data.skip(j).skip(k) + t);
        assert(rest2(m0, q0, ph0, a0, data.skip(j) + t, f) == rest2(m1, q1, ph1, a1, data.skip(j).skip(k) + t, f));
    }
}

/// A payload step's error, whatever follows.
proof fn lemma_compose_pay_err(
    all0: Seq<u8>,
    data: Seq<u8>,
    j: int,
    m0: SMode,
    q0: Seq<u8>,
    ph0: Phase,
    a0: Seq<SpecReqEvent>,
    t0: Seq<u8>,
    a1: Seq<SpecReqEvent>,
    e: ReqError,
)
    requires
        0 <= j <= data.len(),
        t0.len() == 0,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m0, q0, ph0, a0, t0 + (data.skip(j) + t), f),
        forall|t: Seq<u8>, f: bool| #[trigger] rest2(m0, q0, ph0, a0, data.skip(j) + t, f) == (a1, Some(e)),
    ensures
        forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a1, Some(e)),
{
    assert forall|f: bool| #[trigger] rfc_request_stream(all0 + data, f) == (a1, Some(e)) by {
        let t = Seq::<u8>::empty();
        assert(all0 + data + t =~= all0 + data);
        assert(t0 + (data.skip(j) + t) =~= data.skip(j) + t);
        assert(rest2(m0, q0, ph0, a0, data.skip(j) + t, f) == (a1, Some(e)));
    }
}

/// HEADERS payload bytes fed: the payload so far grows by them.
proof fn lemma_hdr_step(data: Seq<u8>, j: int, k: int, n: u64, q: Seq<u8>, ph: Phase, a: Seq<SpecReqEvent>)
    requires
        0 <= j <= j + k <= data.len(),
        k <= n,
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(SMode::Headers(n), q, ph, a, data.skip(j) + t, f) == rest2(
                SMode::Headers((n - k) as u64),
                q + data.subrange(j, j + k),
                ph,
                a,
                data.skip(j).skip(k) + t,
                f,
            ),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rest2(SMode::Headers(n), q, ph, a, data.skip(j) + t, f) == rest2(
            SMode::Headers((n - k) as u64),
            q + data.subrange(j, j + k),
            ph,
            a,
            data.skip(j).skip(k) + t,
            f,
        ) by {
        lemma_skip_split(data, j, k, t);
        lemma_hdr_feed(q, n, ph, a, data.subrange(j, j + k), data.skip(j + k) + t, f);
    }
}

/// The per-byte charge split at `k` of `r` remaining bytes.
proof fn lemma_ub(r: nat, k: nat)
    requires
        k <= r,
    ensures
        c_ub() * r == c_ub() * k + c_ub() * (r - k) as nat,
        c_ub() * k == c_hd_byte() * k + k,
        c_ub() * r >= r,
        k >= 1 ==> c_ub() * k >= c_fhdr() + 1 + k,
{
    assert(c_ub() * r == c_ub() * k + c_ub() * (r - k) as nat) by (nonlinear_arith)
        requires
            k <= r,
    ;
    assert(c_ub() * k == c_hd_byte() * k + k) by (nonlinear_arith);
    assert(c_ub() * r == c_hd_byte() * r + r) by (nonlinear_arith);
    if k >= 1 {
        assert(c_ub() * k >= c_fhdr() + 1 + k) by (nonlinear_arith)
            requires
                k >= 1,
        ;
    }
}

/// The call's start: the stream's split with all of `data` to come.
proof fn lemma_start(all0: Seq<u8>, data: Seq<u8>, acc0: Seq<SpecReqEvent>, m: SMode, q: Seq<u8>, ph: Phase, tk: Seq<u8>)
    requires
        split2(all0, acc0, m, q, ph, tk),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m, q, ph, acc0, tk + (data.skip(0) + t), f),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream(all0 + data + t, f) == rest2(m, q, ph, acc0, tk + (data.skip(0) + t), f) by {
        assert(all0 + data + t =~= all0 + (data + t));
        assert(data.skip(0) =~= data);
        assert(rfc_request_stream(all0 + (data + t), f) == rest2(m, q, ph, acc0, tk + (data + t), f));
    }
}

/// The call's end: the split of everything received.
proof fn lemma_finish(all0: Seq<u8>, data: Seq<u8>, a: Seq<SpecReqEvent>, m: SMode, q: Seq<u8>, ph: Phase, tk: Seq<u8>)
    requires
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_request_stream(all0 + data + t, f) == rest2(m, q, ph, a, tk + (data.skip(data.len() as int) + t), f),
    ensures
        split2(all0 + data, a, m, q, ph, tk),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream((all0 + data) + t, f) == rest2(m, q, ph, a, tk + t, f) by {
        assert(data.skip(data.len() as int) + t =~= t);
        assert(rfc_request_stream(all0 + data + t, f) == rest2(m, q, ph, a, tk + (data.skip(data.len() as int) + t), f));
    }
}

impl<H: HeadDec> ReqStream<H> {
    /// A frame-header byte.
    fn st_tok(
        &mut self,
        data: &[u8],
        j: usize,
        out: &mut ReqOut,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<usize, ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data@, j as int),
            settled(old(self).mode),
            old(self).mode is Frames,
            j < data@.len(),
            old(bud).n() >= need(old(self).ph, *old(out), data@.len(), j as nat),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + (match r {
                Ok(j1) => may_ask(*final(self), *final(out), data@.len(), j1 as nat),
                Err(_) => 0,
            }) <= old(bud).asked() + may_ask(*old(self), *old(out), data@.len(), j as nat),
            final(bud).asked() <= old(bud).asked(),
            stepped(
                *old(self),
                *old(out),
                *final(self),
                *final(out),
                acc0,
                all0,
                data@,
                j as int,
                r,
                old(bud).n() - final(bud).n(),
            ),
            r matches Err(e) ==> allowed_req_err(all0 + data@, true, e) && allowed_req_err(all0 + data@, false, e),
            old(self).ph is Trailers ==> final(self).ph is Trailers,
    {
        hide(rfc_headers);
        hide(rfc_req);
        hide(rfc_request_stream);
        hide(push_all);
        hide(rest2);
        reveal(at);
        proof {
            lemma_may_ask(*self, *out, acc0, all0, data@, j as int);
        }
        let ghost a = push_all(acc0, out.events());
        let ghost t0 = tokv(self.tok, self.tlen);
        let ghost q = self.q();
        proof {
            lemma_ub((data@.len() - j) as nat, 1);
        }
        tick(Tracked(bud), 1);
        let x = data[j];
        let r = tok_step_b(
            &mut self.tok,
            &mut self.tlen,
            x,
            &self.ph,
            &mut self.mode,
            Ghost(q),
            Ghost(a),
            Tracked(bud),
        );
        match r {
            Err(e) => {
                proof {
                    lemma_compose_tok_err(all0, data@, j as int, q, self.ph, a, t0, e);
                }
                Err(e)
            },
            Ok(()) => {
                proof {
                    lemma_compose_tok(all0, data@, j as int, SMode::Frames, q, self.ph, a, t0, self.mode, tokv(self.tok, self.tlen));
                    lemma_frame_header_bounds(tokv(self.tok, self.tlen));
                }
                match self.mode {
                    SMode::Headers(n) => {
                        self.hd = Some(H::new());
                        if n == 0 {
                            return self.complete_b(data, j + 1, out, Ghost(acc0), Ghost(all0), Tracked(bud));
                        }
                        Ok(j + 1)
                    },
                    _ => Ok(j + 1),
                }
            },
        }
    }

    /// Bytes of an unknown payload.
    fn st_skip(
        &mut self,
        data: &[u8],
        j: usize,
        out: &mut ReqOut,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<usize, ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data@, j as int),
            settled(old(self).mode),
            old(self).mode is Unknown,
            j < data@.len(),
            old(bud).n() >= need(old(self).ph, *old(out), data@.len(), j as nat),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + (match r {
                Ok(j1) => may_ask(*final(self), *final(out), data@.len(), j1 as nat),
                Err(_) => 0,
            }) <= old(bud).asked() + may_ask(*old(self), *old(out), data@.len(), j as nat),
            final(bud).asked() <= old(bud).asked(),
            stepped(
                *old(self),
                *old(out),
                *final(self),
                *final(out),
                acc0,
                all0,
                data@,
                j as int,
                r,
                old(bud).n() - final(bud).n(),
            ),
            r matches Err(e) ==> allowed_req_err(all0 + data@, true, e) && allowed_req_err(all0 + data@, false, e),
            old(self).ph is Trailers ==> final(self).ph is Trailers,
    {
        hide(rfc_headers);
        hide(rfc_req);
        hide(rfc_request_stream);
        hide(push_all);
        reveal(at);
        proof {
            lemma_may_ask(*self, *out, acc0, all0, data@, j as int);
        }
        let ghost a = push_all(acc0, out.events());
        let ghost t0 = tokv(self.tok, self.tlen);
        let ghost q = self.q();
        let ghost m0 = self.mode;
        proof {
            lemma_ub((data@.len() - j) as nat, 1);
        }
        tick(Tracked(bud), 1);
        let r = slice_subrange(data, j, data.len());
        assert(r@ =~= data@.skip(j as int));
        assert(t0 =~= Seq::<u8>::empty());
        let k = skip_step(r, Ghost(self.ph), &mut self.mode, Ghost(q), Ghost(a));
        proof {
            lemma_ub((data@.len() - j) as nat, k as nat);
            lemma_compose_pay(all0, data@, j as int, k as int, m0, q, self.ph, a, t0, self.mode, q, self.ph, a, t0);
        }
        Ok(j + k)
    }

    /// Bytes of a DATA payload.
    fn st_data(
        &mut self,
        data: &[u8],
        j: usize,
        out: &mut ReqOut,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<usize, ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data@, j as int),
            settled(old(self).mode),
            old(self).mode is Data,
            j < data@.len(),
            old(bud).n() >= need(old(self).ph, *old(out), data@.len(), j as nat),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + (match r {
                Ok(j1) => may_ask(*final(self), *final(out), data@.len(), j1 as nat),
                Err(_) => 0,
            }) <= old(bud).asked() + may_ask(*old(self), *old(out), data@.len(), j as nat),
            stepped(
                *old(self),
                *old(out),
                *final(self),
                *final(out),
                acc0,
                all0,
                data@,
                j as int,
                r,
                old(bud).n() - final(bud).n(),
            ),
            r matches Err(e) ==> allowed_req_err(all0 + data@, true, e) && allowed_req_err(all0 + data@, false, e),
            old(self).ph is Trailers ==> final(self).ph is Trailers,
    {
        hide(rfc_headers);
        hide(rfc_req);
        hide(rfc_request_stream);
        hide(push_all);
        reveal(at);
        proof {
            lemma_may_ask(*self, *out, acc0, all0, data@, j as int);
        }
        let ghost a = push_all(acc0, out.events());
        let ghost ah = acc_head(acc0, *out);
        let ghost t0 = tokv(self.tok, self.tlen);
        let ghost q = self.q();
        let ghost m0 = self.mode;
        let ghost ph0 = self.ph;
        proof {
            lemma_acc_body(acc0, *out);
            lemma_ub((data@.len() - j) as nat, 1);
        }
        tick(Tracked(bud), 1);
        let r = slice_subrange(data, j, data.len());
        assert(r@ =~= data@.skip(j as int));
        assert(t0 =~= Seq::<u8>::empty());
        let res = data_step_b(r, &mut self.ph, &mut self.mode, &mut out.body, 0, Ghost(q), Ghost(ah), Tracked(bud));
        proof {
            lemma_acc_body(acc0, *out);
            assert(acc_head(acc0, *out) == ah);
        }
        match res {
            Ok(k) => {
                proof {
                    lemma_ub((data@.len() - j) as nat, k as nat);
                    lemma_compose_pay(
                        all0,
                        data@,
                        j as int,
                        k as int,
                        m0,
                        q,
                        ph0,
                        a,
                        t0,
                        self.mode,
                        q,
                        self.ph,
                        push_all(acc0, out.events()),
                        t0,
                    );
                }
                Ok(j + k)
            },
            Err(e) => {
                proof {
                    lemma_compose_pay_err(all0, data@, j as int, m0, q, ph0, a, t0, push_all(acc0, out.events()), e);
                }
                Err(e)
            },
        }
    }

    /// Bytes of a HEADERS payload, to the decoder; at the payload's end, the head or the trailers.
    fn st_hdr(
        &mut self,
        data: &[u8],
        j: usize,
        out: &mut ReqOut,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<usize, ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data@, j as int),
            settled(old(self).mode),
            old(self).mode is Headers,
            j < data@.len(),
            old(bud).n() >= need(old(self).ph, *old(out), data@.len(), j as nat),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + (match r {
                Ok(j1) => may_ask(*final(self), *final(out), data@.len(), j1 as nat),
                Err(_) => 0,
            }) <= old(bud).asked() + may_ask(*old(self), *old(out), data@.len(), j as nat),
            stepped(
                *old(self),
                *old(out),
                *final(self),
                *final(out),
                acc0,
                all0,
                data@,
                j as int,
                r,
                old(bud).n() - final(bud).n(),
            ),
            r matches Err(e) ==> allowed_req_err(all0 + data@, true, e) && allowed_req_err(all0 + data@, false, e),
            old(self).ph is Trailers ==> final(self).ph is Trailers,
    {
        reveal(at);
        proof {
            lemma_may_ask(*self, *out, acc0, all0, data@, j as int);
        }
        let ghost a = push_all(acc0, out.events());
        let ghost t0 = tokv(self.tok, self.tlen);
        let ghost q = self.q();
        let ghost m0 = self.mode;
        tick(Tracked(bud), 1);
        let n = match self.mode {
            SMode::Headers(n) => n,
            _ => 0,
        };
        let rem = data.len() - j;
        let k: usize = if n < rem as u64 {
            n as usize
        } else {
            rem
        };
        let c = slice_subrange(data, j, j + k);
        proof {
            lemma_ub((data@.len() - j) as nat, k as nat);
        }
        let mut cur: Option<H> = None;
        core::mem::swap(&mut cur, &mut self.hd);
        let mut h = match cur {
            Some(h) => h,
            None => {
                proof {
                    assert(false);
                }
                return Err(ReqError::Connection(H3_INTERNAL_ERROR));
            },
        };
        h.feed_b(c, Tracked(bud));
        self.hd = Some(h);
        self.mode = SMode::Headers(n - k as u64);
        proof {
            assert(t0 =~= Seq::<u8>::empty());
            lemma_hdr_step(data@, j as int, k as int, n, q, self.ph, a);
            lemma_compose_pay(
                all0,
                data@,
                j as int,
                k as int,
                m0,
                q,
                self.ph,
                a,
                t0,
                self.mode,
                q + c@,
                self.ph,
                a,
                t0,
            );
        }
        if n == k as u64 {
            self.complete_b(data, j + k, out, Ghost(acc0), Ghost(all0), Tracked(bud))
        } else {
            Ok(j + k)
        }
    }

    /// The call's error: the stream is done, its decoder dropped.
    fn fail_b(
        &mut self,
        out: ReqOut,
        e: ReqError,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Ghost(data): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: (ReqOut, Result<(), ReqError>))
        requires
            failed(*old(self), out, acc0, all0, data, e),
            old(bud).n() >= c_hd_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self).done(),
            final(self).all() == all0 + data,
            final(self).emitted() == push_all(acc0, out.events()),
            r.0 == out,
            r.1 == Err::<(), ReqError>(e),
            rfc_request_stream(final(self).all(), true) == (final(self).emitted(), Some(e)),
            rfc_request_stream(final(self).all(), false) == (final(self).emitted(), Some(e)),
            allowed_req_err(final(self).all(), true, e) && allowed_req_err(final(self).all(), false, e),
            old(bud).n() - final(bud).n() <= c_hd_drop(),
    {
        let mut cur: Option<H> = None;
        core::mem::swap(&mut cur, &mut self.hd);
        match cur {
            Some(h) => h.discard(Tracked(bud)),
            None => {},
        }
        self.done = true;
        self.all = Ghost(all0 + data);
        self.acc = Ghost(push_all(acc0, out.events()));
        (out, Err(e))
    }
}


/// The call's charge covers its first need.
proof fn lemma_need0(ph: Phase, o: ReqOut, d: nat)
    requires
        o.body is None,
    ensures
        need(ph, o, d, 0) + c_hd_drop() <= c_rq_byte() * d + c_rq_call(),
{
    assert(c_rq_byte() * d == c_ub() * d + d) by (nonlinear_arith);
}

impl<H: HeadDec> ReqStream<H> {
    /// The call's bytes are all consumed: with a FIN, the end of the message or the error a FIN there is.
    fn end_b(
        &mut self,
        out: &mut ReqOut,
        fin: bool,
        Ghost(acc0): Ghost<Seq<SpecReqEvent>>,
        Ghost(all0): Ghost<Seq<u8>>,
        Ghost(data): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<(), ReqError>)
        requires
            at(*old(self), *old(out), acc0, all0, data, data.len() as int),
            settled(old(self).mode),
            old(bud).n() >= c_hd_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self).all() == all0 + data,
            final(self).done() == (r is Err || fin),
            final(out).wf(),
            final(self).emitted() == push_all(acc0, final(out).events()),
            rfc_request_stream(final(self).all(), fin) == (final(self).emitted(), err_of(r)),
            r matches Err(e) ==> allowed_req_err(final(self).all(), fin, e),
            final(self).ph == old(self).ph,
            final(out).trailers == old(out).trailers,
            old(bud).n() - final(bud).n() <= c_hd_drop(),
    {
        hide(rfc_headers);
        hide(rfc_req);
        hide(rfc_request_stream);
        hide(push_all);
        reveal(at);
        let ghost a = push_all(acc0, out.events());
        let ghost tk = tokv(self.tok, self.tlen);
        let ghost q = self.q();
        let ghost m = self.mode;
        let ghost ph = self.ph;
        proof {
            lemma_finish(all0, data, a, m, q, ph, tk);
            lemma_end2(m, q, ph, a, tk, fin);
            assert((all0 + data) + Seq::<u8>::empty() =~= all0 + data);
            assert(tk.len() == self.tlen);
        }
        self.all = Ghost(all0 + data);
        self.acc = Ghost(a);
        if !fin {
            return Ok(());
        }
        self.done = true;
        let at_frame = match self.mode {
            SMode::Frames => self.tlen == 0,
            _ => false,
        };
        if at_frame {
            let e: Option<ReqError> = match self.ph {
                Phase::AwaitHeaders => Some(ReqError::Stream(H3_REQUEST_INCOMPLETE)),
                Phase::Body { cl_left: Some(c) } => if c != 0 {
                    Some(ReqError::Stream(H3_MESSAGE_ERROR))
                } else {
                    None
                },
                Phase::Trailers { cl_left: Some(c) } => if c != 0 {
                    Some(ReqError::Stream(H3_MESSAGE_ERROR))
                } else {
                    None
                },
                _ => None,
            };
            match e {
                Some(e) => Err(e),
                None => {
                    let ghost o0 = *out;
                    out.end = true;
                    proof {
                        assert(out.events() =~= o0.events().push(SpecReqEvent::End));
                        lemma_acc_push(acc0, o0, *out, SpecReqEvent::End);
                    }
                    self.acc = Ghost(push_all(acc0, out.events()));
                    Ok(())
                },
            }
        } else {
            let mut cur: Option<H> = None;
            core::mem::swap(&mut cur, &mut self.hd);
            match cur {
                Some(h) => h.discard(Tracked(bud)),
                None => {},
            }
            Err(ReqError::Connection(H3_FRAME_ERROR))
        }
    }

    /// One call: `data` received, then the FIN when `fin`. Returns the call's events and, once the stream fails, the
    /// error `rfc_request_stream` reports. O(d + 1): `c_rq_byte()` per byte and `c_rq_call()`.
    pub fn on_data_b(&mut self, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: (
        ReqOut,
        Result<(), ReqError>,
    ))
        requires
            old(self).wf(),
            !old(self).done(),
            old(bud).n() >= c_rq_byte() * data@.len() + c_rq_call(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + 2 * hd_bytes_max() + data@.len() + 1,
            final(self).wf(),
            final(self).all() == old(self).all() + data@,
            final(self).done() == (r.1 is Err || fin),
            r.0.wf(),
            final(self).emitted() == push_all(old(self).emitted(), r.0.events()),
            rfc_request_stream(final(self).all(), fin) == (final(self).emitted(), err_of(r.1)),
            r.1 matches Err(e) ==> allowed_req_err(final(self).all(), fin, e),
            (old(self).in_trailers() || r.0.trailers is Some) ==> final(self).in_trailers(),
            old(bud).n() - final(bud).n() <= c_rq_byte() * data@.len() + c_rq_call(),
    {
        let ghost acc0 = self.acc@;
        let ghost all0 = self.all@;
        let ghost b0 = bud.n();
        let ghost d = data@.len();
        let out0 = ReqOut::new();
        let mut out = out0;
        let ghost need0 = need(self.ph, out0, d, 0);
        proof {
            reveal(at);
            lemma_start(all0, data@, acc0, self.mode, self.q(), self.ph, tokv(self.tok, self.tlen));
            assert(push_all(acc0, out.events()) == acc0);
            lemma_need0(self.ph, out0, d);
        }
        proof {
            lemma_may_ask(*self, out, acc0, all0, data@, 0);
        }
        let mut j: usize = 0;
        while j < data.len()
            invariant
                owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
                sized() ==> bud.asked() + may_ask(*self, out, d, j as nat) <= old(bud).asked() + may_ask(*old(self), out0, d, 0),
                at(*self, out, acc0, all0, data@, j as int),
                settled(self.mode),
                acc0 == old(self).emitted(),
                all0 == old(self).all(),
                b0 == old(bud).n(),
                d == data@.len(),
                b0 - bud.n() + need(self.ph, out, d, j as nat) <= need0,
                b0 >= need0 + c_hd_drop(),
                need0 + c_hd_drop() <= c_rq_byte() * d + c_rq_call(),
                old(self).ph is Trailers ==> self.ph is Trailers,
            decreases d - j,
        {
            let res = match self.mode {
                SMode::Frames => self.st_tok(data, j, &mut out, Ghost(acc0), Ghost(all0), Tracked(bud)),
                SMode::Unknown(_) => self.st_skip(data, j, &mut out, Ghost(acc0), Ghost(all0), Tracked(bud)),
                SMode::Data(_) => self.st_data(data, j, &mut out, Ghost(acc0), Ghost(all0), Tracked(bud)),
                SMode::Headers(_) => self.st_hdr(data, j, &mut out, Ghost(acc0), Ghost(all0), Tracked(bud)),
            };
            match res {
                Ok(j1) => {
                    j = j1;
                },
                Err(e) => {
                    return self.fail_b(out, e, Ghost(acc0), Ghost(all0), Ghost(data@), Tracked(bud));
                },
            }
        }
        proof {
            lemma_may_ask(*self, out, acc0, all0, data@, j as int);
        }
        let r = self.end_b(&mut out, fin, Ghost(acc0), Ghost(all0), Ghost(data@), Tracked(bud));
        (out, r)
    }
}

} // verus!
