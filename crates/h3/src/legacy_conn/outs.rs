//! `LegacyH3Conn`'s outputs: the eager `Output` `H3Conn` had before the F-H3 cutover (moved here unchanged, with the
//! spec fns, lemmas and the `Vec` response writer typed over it). It views into the shared `SpecOutput`.
use super::*;
// A spec fn: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use crate::api::h3_resp_too_long;

verus! {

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
pub(crate) proof fn lemma_one_write(o0: Seq<Output>, out: Seq<Output>, w: Output, id: u64, r: SpecResponse)
    requires
        out == o0.push(w),
        match w@ {
            SpecOutput::StreamWrite { stream_id, data, fin } => stream_id == id && fin && response_wire(data, r),
            _ => false,
        },
    ensures
        extends(o0, out),
        one_response(added(o0, out), id, r),
{
    hide(response_wire);
    lemma_added_refl(o0);
    lemma_added_push(o0, o0, w);
    assert(added(o0, out) =~= seq![w@]);
}

/// Writes `r` on `id` with FIN, `:status` first. `false` (nothing written): the field section
/// exceeds the peer's limit, or a frame would be too long to encode.
#[verifier::spinoff_prover]
pub(crate) fn write_response(id: u64, r: &Response, peer: Option<u64>, out: &mut Vec<Output>) -> (ok: bool)
    requires
        valid_response(r@, false) || valid_response(r@, true),
    ensures
        extends(old(out)@, final(out)@),
        ok ==> fits_peer(peer, fields_size(resp_fields(r@))) && one_response(
            added(old(out)@, final(out)@),
            id,
            r@,
        ),
        !ok ==> final(out)@ == old(out)@,
        !ok && r@.headers.len() == 0 && r@.body.len() == 0 ==> !fits_peer(
            peer,
            fields_size(resp_fields(r@)),
        ),
        !ok ==> !fits_peer(peer, fields_size(resp_fields(r@))) || h3_resp_too_long(r@),
{
    hide(response_wire);
    hide(one_response);
    hide(rfc_decode_field_section);
    hide(rfc_frame_header);
    hide(spec_frame_bytes);
    hide(spec_varint);
    // the status line and the headers, in an exact buffer (design §6.6); unreachable guard (no `Vec` of 48-byte lines is
    // that long) so that `1 + len` needs no overflow proof
    if r.headers.len() == usize::MAX {
        proof {
            lemma_added_refl(out@);
        }
        return false;
    }
    let mut fields: CapVec<FieldLine> = CapVec::new(1 + r.headers.len());
    fields.push(status_line(r.status));
    proof {
        assert(fields_view(fields@) =~= seq![(lit_status(), status_digits(r.status))]);
    }
    copy_fields(r.headers.as_slice(), &mut fields);
    proof {
        assert(fields_view(fields@) == resp_fields(r@));
    }
    if !fits_peer_x(fields.as_slice(), peer) {
        proof {
            lemma_added_refl(out@);
        }
        return false;
    }
    proof {
        assert forall|i: int| 0 <= i < fields@.len() implies #[trigger] fields@[i].name@.len()
            <= PREFIX_INT_MAX && fields@[i].value@.len() <= PREFIX_INT_MAX by {
            assert(fields_view(fields@)[i] == fields@[i]@);
            if i > 0 {
                assert(resp_fields(r@)[i] == r@.headers[i - 1]);
                assert(resp_header_ok(r@.headers[i - 1]));
            }
        }
    }
    let mut enc: Vec<u8> = Vec::new();
    encode_field_section(fields.as_slice(), &mut enc);
    if enc.len() as u64 > VARINT_MAX || r.body.len() as u64 > VARINT_MAX {
        proof {
            lemma_added_refl(out@);
            lemma_fs_ls(fields_view(fields@));
            if r@.headers.len() == 0 {
                assert(fields_view(fields@).len() == 1);
                assert(fields_view(fields@)[0] == fields@[0]@);
                assert(enc@.len() <= 262);
            }
        }
        return false;
    }
    let mut data: Vec<u8> = Vec::new();
    put_frame(FRAME_HEADERS, &enc, &mut data);
    if r.body.len() > 0 {
        put_frame(FRAME_DATA, &r.body, &mut data);
    }
    proof {
        assert(enc@.skip(0) =~= enc@);
        assert(data@ =~= spec_frame_bytes(FRAME_HEADERS, enc@) + body_frames(r.body@));
        lemma_fs_ls(resp_fields(r@));
        lemma_write_wire(enc@, data@, r@);
    }
    let ghost o0 = out@;
    let w = Output::StreamWrite { stream_id: id, data, fin: true };
    out.push(w);
    proof {
        lemma_one_write(o0, out@, w, id, r@);
    }
    true
}


} // verus!
