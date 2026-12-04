//! The HTTP/3 server connection (RFC 9114): dispatch by stream ID to the verified stream machines
//! (`h3::request`, `h3::uni`), our control stream (one SETTINGS frame, then GOAWAYs), responses,
//! and the connection-error latch. Sans-IO: QUIC stream events in, `Output`s out.
//!
//! Contract with the QUIC layer: stream IDs follow RFC 9000 §2.1, and no data is delivered on a
//! stream after its FIN or the peer's reset. Data that was in flight when we sent STOP_SENDING
//! may still arrive; it is ignored until the stream's FIN or reset.
//!
//! Caller obligations (Phase 3c; stated here, not proven by this module):
//! - **Bounded streams.** The tracked streams grow with every peer stream, and nothing here caps
//!   them. The QUIC layer advertises bounded `initial_max_streams_bidi`/`_uni` and re-credits a
//!   stream (MAX_STREAMS) only once `H3Conn` has forgotten it (`!req_known` / `!uni_known`).
//! - **`start()` first.** Call `start` as soon as the transport can send, before delivering any
//!   stream event or calling `send_response`, so SETTINGS opens our control stream before any
//!   response is written (RFC 9114 §6.2.1, §7.2.4.2). Nothing else here calls it, except
//!   `shutdown`.
//! - **At least 3 peer uni streams.** Encode `initial_max_streams_uni >= MIN_PEER_UNI_STREAMS`
//!   (3) in our transport parameters (RFC 9114 §6.2); the constant alone enforces nothing.
//! - **Aborted requests.** A peer reset of a request whose response was already sent (or whose
//!   sending part the peer stopped), i.e. `send_open` is false, outputs nothing. The caller
//!   knows it delivered `on_stream_reset`, and tells the application that any `RequestBody`
//!   stream for that request has been aborted.
use vstd::prelude::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::slice::slice_to_vec;
use wire::varint::VARINT_MAX;
#[allow(unused_imports)]
use wire::varint::*;

use crate::codes::*;
use crate::frame::*;
pub use crate::limits::*;
use crate::message::*;
use crate::qpack::field_section::*;
use crate::request::{ReqError, ReqEvent, RequestStream, SpecReqEvent, MAX_REQ_EVENTS};
use byteq::avl::{first, get_le, join, join2, pop_min, split, Tree};
// Its spec fns and lemmas, used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use byteq::avl::*;
use byteq::capvec::CapVec;
use byteq::budget::{tick, Budget};
use crate::uni::{SeenUni, SpecUniEvent, UniEvent, UniKind, UniStream};
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::qpack::int::*;
#[allow(unused_imports)]
use crate::qpack::static_table::*;
#[allow(unused_imports)]
use crate::{request, uni};


pub mod spec_control;
#[allow(unused_imports)]
pub use spec_control::*;
pub mod spec_responses;
#[allow(unused_imports)]
pub use spec_responses::*;
pub mod spec_requests;
#[allow(unused_imports)]
pub use spec_requests::*;
pub mod spec_outs;
#[allow(unused_imports)]
pub use spec_outs::*;
mod spec_calls;
#[allow(unused_imports)]
pub use spec_calls::*;
pub mod helpers;
#[allow(unused_imports)]
pub use helpers::*;
mod req_state;
#[allow(unused_imports)]
pub use req_state::*;
mod tables;
#[allow(unused_imports)]
pub use tables::*;
mod feed;
#[allow(unused_imports)]
pub use feed::*;
mod shutdown;
#[allow(unused_imports)]
pub use shutdown::*;
mod stream_data;
#[allow(unused_imports)]
pub use stream_data::*;
mod respond;
#[allow(unused_imports)]
pub use respond::*;
mod view;
#[allow(unused_imports)]
pub use view::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

/// What the connection asks of the QUIC layer and the application.
pub enum Output {
    StreamWrite { stream_id: u64, data: Vec<u8>, fin: bool },
    ResetStream { stream_id: u64, code: u64 },
    StopSending { stream_id: u64, code: u64 },
    CloseConnection { code: u64 },
    Request { stream_id: u64, head: Request },
    /// Request content as it arrives; never empty.
    RequestBody { stream_id: u64, data: Vec<u8> },
    RequestEnd { stream_id: u64, trailers: Vec<FieldLine> },
}

impl byteq::capvec::SlotType for Output {

}

pub enum SpecOutput {
    StreamWrite { stream_id: u64, data: Seq<u8>, fin: bool },
    ResetStream { stream_id: u64, code: u64 },
    StopSending { stream_id: u64, code: u64 },
    CloseConnection { code: u64 },
    Request { stream_id: u64, head: SpecRequest },
    RequestBody { stream_id: u64, data: Seq<u8> },
    RequestEnd { stream_id: u64, trailers: Fields },
}

impl View for Output {
    type V = SpecOutput;

    open spec fn view(&self) -> SpecOutput {
        match self {
            Output::StreamWrite { stream_id, data, fin } => SpecOutput::StreamWrite {
                stream_id: *stream_id,
                data: data@,
                fin: *fin,
            },
            Output::ResetStream { stream_id, code } => SpecOutput::ResetStream {
                stream_id: *stream_id,
                code: *code,
            },
            Output::StopSending { stream_id, code } => SpecOutput::StopSending {
                stream_id: *stream_id,
                code: *code,
            },
            Output::CloseConnection { code } => SpecOutput::CloseConnection { code: *code },
            Output::Request { stream_id, head } => SpecOutput::Request {
                stream_id: *stream_id,
                head: head@,
            },
            Output::RequestBody { stream_id, data } => SpecOutput::RequestBody {
                stream_id: *stream_id,
                data: data@,
            },
            Output::RequestEnd { stream_id, trailers } => SpecOutput::RequestEnd {
                stream_id: *stream_id,
                trailers: fields_view(trailers@),
            },
        }
    }
}

pub open spec fn outs_view(s: Seq<Output>) -> Seq<SpecOutput> {
    s.map_values(|o: Output| o@)
}

/// `o1` is `o0` with outputs appended.
pub open spec fn extends(o0: Seq<Output>, o1: Seq<Output>) -> bool {
    o0.len() <= o1.len() && o1.take(o0.len() as int) == o0
}

/// The outputs appended to `o0`.
pub open spec fn added(o0: Seq<Output>, o1: Seq<Output>) -> Seq<SpecOutput> {
    outs_view(o1.skip(o0.len() as int))
}


// =============================================================================
// The connection
// =============================================================================

/// A tracked request stream (its entry in `H3Conn::reqs`); kept here so its path stays `h3::conn::ReqEntry`.
struct ReqEntry {
    id: u64,
    stream: RequestStream,
    /// Request bytes are still processed: no FIN, error or internal answer yet.
    rx_open: bool,
    /// The peer's sending part has ended (FIN seen).
    fin_seen: bool,
    /// The request head was delivered to the application.
    head: bool,
    /// The delivered request's method is HEAD (its response carries no content).
    is_head: bool,
    /// Our sending part is open: no response, reset, or peer STOP_SENDING yet.
    send_open: bool,
    /// A trailer section received, held until the request ends.
    trailers: Vec<FieldLine>,
}

/// A tracked peer uni stream.
struct UniEntry {
    id: u64,
    stream: UniStream,
}

pub struct H3Conn {
    closed: bool,
    started: bool,
    seen: SeenUni,
    /// The tracked request streams, keyed by ID (boxed: a tree node stays small, so an update's node rebuilds stay
    /// within an input call's allocation budget).
    reqs: Tree<Box<ReqEntry>>,
    /// The tracked peer uni streams, keyed by ID.
    unis: Tree<Box<UniEntry>>,
    /// The highest client bidirectional stream ID accepted (processed, not rejected).
    highest: Option<u64>,
    /// The last GOAWAY ID we sent.
    goaway: Option<u64>,
    /// The peer's SETTINGS_MAX_FIELD_SECTION_SIZE, once received.
    peer_max: Option<u64>,
    /// Every byte we have written on our control stream.
    ctrl: Ghost<Seq<u8>>,
    goaways: Ghost<Seq<u64>>,
    /// Per request stream: bytes fed to its machine, its events, the held trailer section.
    rhist: Ghost<Map<u64, RHist>>,
    /// Per peer uni stream: bytes fed to its machine, its `seen_before`, its events.
    uhist: Ghost<Map<u64, UHist>>,
    /// The tracked request streams and their states (mirrors `reqs`).
    rstate: Ghost<Map<u64, ReqState>>,
    /// The tracked peer uni streams (mirrors `unis`).
    uset: Ghost<Set<u64>>,
}

/// What every call guarantees: the invariant, outputs only appended, nothing at all once
/// closed, a CloseConnection only as the closing call's last output, our control-stream bytes

impl H3Conn {
    pub open(self) spec fn closed(&self) -> bool {
        self.closed
    }

    /// Every byte we have written on our control stream (stream 3).
    pub open(self) spec fn ctrl_bytes(&self) -> Seq<u8> {
        self.ctrl@
    }

    /// The GOAWAY IDs we have sent, in order.
    pub open(self) spec fn goaways(&self) -> Seq<u64> {
        self.goaways@
    }

    pub open(self) spec fn highest_accepted(&self) -> Option<u64> {
        self.highest
    }

    pub open(self) spec fn peer_max_field_section(&self) -> Option<u64> {
        self.peer_max
    }

    /// The state of request stream `id`, while the connection tracks it.
    pub open(self) spec fn req_state(&self, id: u64) -> Option<ReqState> {
        if self.rstate@.contains_key(id) {
            Some(self.rstate@[id])
        } else {
            None
        }
    }

    /// The connection tracks request stream `id` (it may be finished or abandoned).
    pub open spec fn req_known(&self, id: u64) -> bool {
        self.req_state(id) is Some
    }

    /// Request stream `id` is still being received and processed.
    pub open spec fn req_receiving(&self, id: u64) -> bool {
        match self.req_state(id) {
            Some(s) => s.receiving,
            None => false,
        }
    }

    /// Request stream `id` had its head delivered and has no response yet.
    pub open spec fn req_respondable(&self, id: u64) -> bool {
        match self.req_state(id) {
            Some(s) => s.head && s.send_open,
            None => false,
        }
    }

    pub open(self) spec fn req_hist(&self, id: u64) -> (Seq<u8>, Seq<SpecReqEvent>, Fields) {
        self.rhist@[id]
    }

    /// The bytes stream `id`'s machine holds from earlier calls, while the connection is open and the stream is still
    /// received: the frame a call may complete from them is the entry points' `F` term, under REQ_BUF_CAP (UNI_BUF_CAP
    /// for a uni stream) by `lemma_buffered_of`.
    pub open(self) spec fn buffered_of(&self, id: u64) -> nat {
        if self.closed {
            0
        } else if id % 4 == 0 && tv(self.reqs).contains_key(id) && tv(self.reqs)[id].rx_open {
            tv(self.reqs)[id].stream.buffered()
        } else if id % 4 == 2 && tv(self.unis).contains_key(id) {
            tv(self.unis)[id].stream.buffered()
        } else {
            0
        }
    }

    /// The connection tracks peer uni stream `id`.
    pub open(self) spec fn uni_known(&self, id: u64) -> bool {
        self.uset@.contains(id)
    }

    pub open(self) spec fn uni_hist(&self, id: u64) -> (Seq<u8>, SeenUni, Seq<SpecUniEvent>) {
        self.uhist@[id]
    }

    /// The critical stream types (control, QPACK encoder, QPACK decoder) the peer has opened:
    /// the `SeenUni` every new uni stream's type is checked against (`uni_fed`).
    pub open(self) spec fn uni_seen(&self) -> SeenUni {
        self.seen
    }

    pub open(self) spec fn wf(&self) -> bool {
        &&& self.ctrl_inv()
        &&& !self.closed ==> tables_ok(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@)
    }

    /// The control-stream and GOAWAY part of the invariant (kept even once closed).
    spec fn ctrl_inv(&self) -> bool {
        &&& nonincreasing(self.goaways@)
        &&& forall|i: int| 0 <= i < self.goaways@.len() ==> #[trigger] self.goaways@[i] <= VARINT_MAX
        &&& self.ctrl@ == if self.started {
            ctrl_preamble() + goaway_frames(self.goaways@)
        } else {
            Seq::empty()
        }
        &&& !self.started ==> self.goaways@.len() == 0
        &&& self.goaway == if self.goaways@.len() == 0 {
            None::<u64>
        } else {
            Some(self.goaways@.last())
        }
        &&& (self.highest is Some && self.goaway is Some) ==> self.highest->0 < self.goaway->0
        &&& self.highest is Some ==> self.highest->0 % 4 == 0
        &&& forall|i: int| 0 <= i < self.goaways@.len() ==> #[trigger] self.goaways@[i] % 4 == 0
    }

    /// What the invariant means for our control stream and GOAWAYs: nothing written yet, or the
    /// stream type and one SETTINGS frame (`theorem_ctrl_preamble`) followed only by GOAWAY
    /// frames with non-increasing client-bidi IDs (RFC 9114 §5.2, §7.2.6), all above the highest
    /// request we accepted (`highest_accepted`, which `on_stream_data` raises to every accepted
    /// stream's ID and nothing else changes).
    pub proof fn theorem_wf(c: H3Conn)
        requires
            c.wf(),
        ensures
            c.ctrl_bytes() == Seq::<u8>::empty() || c.ctrl_bytes() == ctrl_preamble()
                + goaway_frames(c.goaways()),
            c.ctrl_bytes() == Seq::<u8>::empty() ==> c.goaways().len() == 0,
            nonincreasing(c.goaways()),
            c.highest_accepted() is Some && c.goaways().len() > 0 ==> c.highest_accepted()->0
                < c.goaways().last(),
            c.highest_accepted() is Some ==> c.highest_accepted()->0 % 4 == 0,
            forall|i: int| 0 <= i < c.goaways().len() ==> #[trigger] c.goaways()[i] % 4 == 0,
            forall|i: int|
                0 <= i < c.goaways().len() && c.highest_accepted() is Some ==> c.highest_accepted()->0
                    < #[trigger] c.goaways()[i],
    {
        if !c.started {
        } else {
            assert(ctrl_preamble().len() > 0);
        }
        if c.goaways@.len() > 0 {
            assert forall|i: int| 0 <= i < c.goaways().len() && c.highest_accepted() is Some implies c.highest_accepted()->0
                < #[trigger] c.goaways()[i] by {
                assert(c.goaways@[c.goaways@.len() - 1] <= c.goaways@[i]);
            }
        }
    }

    pub fn new() -> (c: Self)
        ensures
            c.wf(),
            !c.closed(),
            c.ctrl_bytes() == Seq::<u8>::empty(),
            c.goaways() == Seq::<u64>::empty(),
            c.highest_accepted() is None,
            c.peer_max_field_section() is None,
            c.uni_seen() == (SeenUni { control: false, encoder: false, decoder: false }),
            forall|id: u64| !c.req_known(id) && !c.uni_known(id),
    {
        proof {
            reveal(tables_ok);
            reveal(reqs_ok);
            reveal(unis_ok);
            reveal(req_dom);
            reveal(uni_dom);
            reveal(keys_mod);
            assert(tv::<Box<ReqEntry>>(None).dom() =~= Set::<u64>::empty());
            assert(tv::<Box<UniEntry>>(None).dom() =~= Set::<u64>::empty());
        }
        H3Conn {
            closed: false,
            started: false,
            seen: SeenUni { control: false, encoder: false, decoder: false },
            reqs: None,
            unis: None,
            highest: None,
            goaway: None,
            peer_max: None,
            ctrl: Ghost(Seq::empty()),
            goaways: Ghost(Seq::empty()),
            rhist: Ghost(Map::empty()),
            uhist: Ghost(Map::empty()),
            rstate: Ghost(Map::empty()),
            uset: Ghost(Set::empty()),
        }
    }

    /// Outputs CloseConnection and latches the connection closed.
    fn close(&mut self, code: u64, out: &mut CapVec<Output>)
        requires
            old(self).ctrl_inv(),
            !old(self).closed,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(self).wf(),
            final(self).closed,
            final(self).ctrl == old(self).ctrl,
            final(self).goaways == old(self).goaways,
            final(self).highest == old(self).highest,
            final(self).seen == old(self).seen,
            final(self).peer_max == old(self).peer_max,
            final(self).reqs == old(self).reqs,
            final(self).rhist == old(self).rhist,
            final(self).uhist == old(self).uhist,
            final(self).rstate == old(self).rstate,
            final(self).uset == old(self).uset,
            extends(old(out)@, final(out)@),
            added(old(out)@, final(out)@) == seq![SpecOutput::CloseConnection { code }],
            step(*old(self), *final(self), old(out)@, final(out)@),
    {
        let ghost o0 = out@;
        let w = Output::CloseConnection { code };
        out.push(w);
        self.closed = true;
        proof {
            lemma_added_refl(o0);
            lemma_added_push(o0, o0, w);
            assert(added(o0, out@) =~= seq![w@]);
            lemma_writes_one(w@, 3);
            assert(self.ctrl@ + Seq::<u8>::empty() =~= self.ctrl@);
            assert(self.goaways@.take(self.goaways@.len() as int) =~= self.goaways@);
        }
    }

    /// Nothing output, nothing changed that `step` sees.
    proof fn lemma_idle(c: H3Conn, o: Seq<Output>)
        requires
            c.wf(),
        ensures
            step(c, c, o, o),
    {
        lemma_added_refl(o);
        assert(c.ctrl@ + Seq::<u8>::empty() =~= c.ctrl@);
        assert(c.goaways@.take(c.goaways@.len() as int) =~= c.goaways@);
        assert(writes_on(Seq::<SpecOutput>::empty(), 3) == Seq::<u8>::empty());
    }

    pub open spec fn start_ensures(old: H3Conn, new: H3Conn, old_out: Vec<Output>, new_out: Vec<Output>) -> bool {
        &&& step(old, new, old_out@, new_out@)
        &&& new.closed() == old.closed()
        &&& new.goaways() == old.goaways()
        &&& new.highest_accepted() == old.highest_accepted()
        &&& frame(old, new, None::<u64>)
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() ==> new.ctrl_bytes().len() > 0
        &&& !old.closed() && old.ctrl_bytes().len() == 0 ==> new.ctrl_bytes()
            == ctrl_preamble()
        &&& added(old_out@, new_out@) == start_outs(old)
        &&& new.uni_seen() == old.uni_seen()
    }

    pub fn start(&mut self, out: &mut Vec<Output>)
        requires
            old(self).wf(),
        ensures
            Self::start_ensures(*old(self), *final(self), *old(out), *final(out)),
    {
        self.start_body(out)
    }

    /// `start_ensures` over the one fresh output buffer `start_b` returns (its old outputs are empty).
    pub open spec fn start_ensures_b(old: H3Conn, new: H3Conn, new_out: Seq<Output>) -> bool {
        &&& step(old, new, Seq::<Output>::empty(), new_out)
        &&& new.closed() == old.closed()
        &&& new.goaways() == old.goaways()
        &&& new.highest_accepted() == old.highest_accepted()
        &&& frame(old, new, None::<u64>)
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() ==> new.ctrl_bytes().len() > 0
        &&& !old.closed() && old.ctrl_bytes().len() == 0 ==> new.ctrl_bytes()
            == ctrl_preamble()
        &&& added(Seq::<Output>::empty(), new_out) == start_outs(old)
        &&& new.uni_seen() == old.uni_seen()
    }

    /// `start` on the Budget API: its outputs by move, in a buffer of one slot (the most `start` writes).
    pub fn start_b(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= 0x100,
        ensures
            r.wf(),
            r@.len() <= r.cap(),
            Self::start_ensures_b(*old(self), *final(self), r@),
            old(b).n() - final(b).n() <= 0x100,
    {
        tick(Tracked(b), 1);
        tick(Tracked(b), 1);
        let mut out: CapVec<Output> = CapVec::new(1);
        self.start_into_b(&mut out, Tracked(b));
        out
    }

    /// `start_body` on the Budget API, into a buffer with room for its one output.
    pub(super) fn start_into_b(&mut self, out: &mut CapVec<Output>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
            old(b).n() >= 80,
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).closed() == old(self).closed(),
            final(self).goaways() == old(self).goaways(),
            final(self).highest_accepted() == old(self).highest_accepted(),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() ==> final(self).ctrl_bytes().len() > 0,
            !old(self).closed() && old(self).ctrl_bytes().len() == 0 ==> final(self).ctrl_bytes()
                == ctrl_preamble(),
            added(old(out)@, final(out)@) == start_outs(*old(self)),
            final(self).uni_seen() == old(self).uni_seen(),
            old(b).n() - final(b).n() <= 80,
    {
        if self.closed || self.started {
            proof {
                Self::lemma_idle(*self, out@);
                if self.started {
                    assert(self.ctrl@.len() >= ctrl_preamble().len());
                    assert(ctrl_preamble().len() > 0);
                }
            }
            return;
        }
        let ghost o0 = out@;
        let pre = new_preamble_c(Tracked(b));
        let data = pre.into_vec();
        let w = Output::StreamWrite { stream_id: 3, data, fin: false };
        tick(Tracked(b), 1);
        out.push(w);
        self.started = true;
        self.ctrl = Ghost(ctrl_preamble());
        proof {
            lemma_added_refl(o0);
            lemma_added_push(o0, o0, w);
            assert(added(o0, out@) =~= seq![w@]);
            lemma_writes_one(w@, 3);
            assert(goaway_frames(self.goaways@) == Seq::<u8>::empty());
            assert(ctrl_preamble() + Seq::<u8>::empty() =~= ctrl_preamble());
            assert(Seq::<u8>::empty() + ctrl_preamble() =~= ctrl_preamble());
            assert(self.goaways@.take(self.goaways@.len() as int) =~= self.goaways@);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
    //# Endpoints MUST NOT require any data to be received from
    //# the peer prior to sending the SETTINGS frame; settings MUST be sent
    //# as soon as the transport is ready to send data.
    /// Opens our control stream: its type byte and our SETTINGS frame, on server uni stream 3.
    /// Needs nothing from the peer; a second call writes nothing.
    fn start_body(&mut self, out: &mut Vec<Output>)
        requires
            old(self).wf(),
        ensures
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).closed() == old(self).closed(),
            final(self).goaways() == old(self).goaways(),
            final(self).highest_accepted() == old(self).highest_accepted(),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() ==> final(self).ctrl_bytes().len() > 0,
            !old(self).closed() && old(self).ctrl_bytes().len() == 0 ==> final(self).ctrl_bytes()
                == ctrl_preamble(),
            added(old(out)@, final(out)@) == start_outs(*old(self)),
            final(self).uni_seen() == old(self).uni_seen(),
    {
        if self.closed || self.started {
            proof {
                Self::lemma_idle(*self, out@);
                if self.started {
                    assert(self.ctrl@.len() >= ctrl_preamble().len());
                    assert(ctrl_preamble().len() > 0);
                }
            }
            return;
        }
        let ghost o0 = out@;
        let mut data: Vec<u8> = Vec::new();
        data.push(0u8);
        let mut pairs: Vec<(u64, u64)> = Vec::new();
        pairs.push((SETTINGS_MAX_FIELD_SECTION_SIZE, MAX_FIELD_SECTION_SIZE));
        pairs.push((0x21u64, 0u64));
        proof {
            assert(pairs@ =~= our_settings());
            lemma_settings_bounds();
        }
        serialize_settings(pairs.as_slice(), &mut data);
        proof {
            assert(data@ =~= ctrl_preamble());
        }
        let w = Output::StreamWrite { stream_id: 3, data, fin: false };
        out.push(w);
        self.started = true;
        self.ctrl = Ghost(ctrl_preamble());
        proof {
            lemma_added_refl(o0);
            lemma_added_push(o0, o0, w);
            assert(added(o0, out@) =~= seq![w@]);
            lemma_writes_one(w@, 3);
            assert(goaway_frames(self.goaways@) == Seq::<u8>::empty());
            assert(ctrl_preamble() + Seq::<u8>::empty() =~= ctrl_preamble());
            assert(Seq::<u8>::empty() + ctrl_preamble() =~= ctrl_preamble());
            assert(self.goaways@.take(self.goaways@.len() as int) =~= self.goaways@);
        }
    }
}

} // verus!
