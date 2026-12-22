//! `H3Conn`'s outputs (F-H3 cutover, ruling R1): the request's head, content and trailers leave by move in their lazy
//! forms (`SecRequest`, the content's exact `CapVec`, a `Section`), each viewing as the eager form did, so `SpecOutput`
//! and every spec over it are unchanged.
use super::*;
use crate::head::SecRequest;
use crate::qpack::section::Trailers;

verus! {

/// What the connection asks of the QUIC layer and the application.
pub enum Output {
    StreamWrite { stream_id: u64, data: Vec<u8>, fin: bool },
    ResetStream { stream_id: u64, code: u64 },
    StopSending { stream_id: u64, code: u64 },
    CloseConnection { code: u64 },
    /// The request head, held as its field section (read in O(1) per item: `SecRequest`'s accessors).
    Request { stream_id: u64, head: SecRequest },
    /// Request content as it arrives; never empty.
    RequestBody { stream_id: u64, data: CapVec<u8> },
    /// The request's end, with its trailer section (empty when it had none).
    RequestEnd { stream_id: u64, trailers: Trailers },
}

impl byteq::capvec::SlotType for Output {
    fn dropped() {
        byteq::budget::unpaid()
    }
}

impl Output {
    /// The parts of a write.
    pub fn into_write(self) -> (r: (u64, Vec<u8>, bool))
        requires
            self is StreamWrite,
        ensures
            self == (Output::StreamWrite { stream_id: r.0, data: r.1, fin: r.2 }),
    {
        // every variant named, none dropped here: a head's or a trailer section's drop would be unpaid
        match self {
            Output::StreamWrite { stream_id, data, fin } => (stream_id, data, fin),
            Output::Request { stream_id, head } => {
                let _ = core::mem::ManuallyDrop::new(head);
                (stream_id, Vec::new(), false)
            },
            Output::RequestBody { stream_id, data } => {
                let _ = core::mem::ManuallyDrop::new(data);
                (stream_id, Vec::new(), false)
            },
            Output::RequestEnd { stream_id, trailers } => {
                let _ = core::mem::ManuallyDrop::new(trailers);
                (stream_id, Vec::new(), false)
            },
            Output::ResetStream { stream_id, .. } => (stream_id, Vec::new(), false),
            Output::StopSending { stream_id, .. } => (stream_id, Vec::new(), false),
            Output::CloseConnection { .. } => (0, Vec::new(), false),
        }
    }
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
                trailers: trailers@,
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



pub(crate) proof fn lemma_added_refl(o: Seq<Output>)
    ensures
        extends(o, o),
        added(o, o) == Seq::<SpecOutput>::empty(),
{
    assert(o.take(o.len() as int) =~= o);
    assert(added(o, o) =~= Seq::<SpecOutput>::empty());
}

pub(crate) proof fn lemma_added_push(o0: Seq<Output>, o1: Seq<Output>, x: Output)
    requires
        extends(o0, o1),
    ensures
        extends(o0, o1.push(x)),
        added(o0, o1.push(x)) == added(o0, o1).push(x@),
{
    assert(o1.push(x).take(o0.len() as int) =~= o1.take(o0.len() as int));
    assert(added(o0, o1.push(x)) =~= added(o0, o1).push(x@));
}

pub(crate) proof fn lemma_added_trans(o0: Seq<Output>, o1: Seq<Output>, o2: Seq<Output>)
    requires
        extends(o0, o1),
        extends(o1, o2),
    ensures
        extends(o0, o2),
        added(o0, o2) == added(o0, o1) + added(o1, o2),
{
    assert(o2.take(o0.len() as int) =~= o2.take(o1.len() as int).take(o0.len() as int));
    assert forall|i: int| 0 <= i < o1.len() - o0.len() implies o2.skip(o0.len() as int)[i]
        == o1.skip(o0.len() as int)[i] by {
        assert(o2.take(o1.len() as int)[o0.len() + i] == o2[o0.len() + i]);
    }
    assert(added(o0, o2) =~= added(o0, o1) + added(o1, o2));
}

/// `write_response`'s one output.
pub(crate) proof fn lemma_one_write(o0: Seq<Output>, out: Seq<Output>, w: Output, id: u64, r: SpecResponse, fin0: bool)
    requires
        out == o0.push(w),
        match w@ {
            SpecOutput::StreamWrite { stream_id, data, fin } => stream_id == id && fin == fin0 && response_wire(data, r),
            _ => false,
        },
    ensures
        extends(o0, out),
        one_response_f(added(o0, out), id, r, fin0),
{
    hide(response_wire);
    lemma_added_refl(o0);
    lemma_added_push(o0, o0, w);
    assert(added(o0, out) =~= seq![w@]);
}


} // verus!
