//! Specs: our control stream.
use super::*;

verus! {

// =============================================================================
// Specs: our control stream
// =============================================================================

pub open spec fn our_settings() -> Seq<(u64, u64)> {
    seq![(SETTINGS_MAX_FIELD_SECTION_SIZE, MAX_FIELD_SECTION_SIZE), (0x21u64, 0u64)]
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-3.2
//# After the QUIC connection is
//# established, a SETTINGS frame MUST be sent by each endpoint as the
//# initial frame of their respective HTTP control stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# Each side MUST initiate a single control stream at the beginning of
//# the connection and send its SETTINGS frame as the first frame on this
//# stream.
/// The start of our control stream (server uni stream 3): its type, then our SETTINGS frame:
/// MAX_FIELD_SECTION_SIZE and one grease setting.
pub open spec fn ctrl_preamble() -> Seq<u8> {
    seq![0u8] + spec_frame_bytes(FRAME_SETTINGS, spec_pairs_bytes(our_settings()))
}

pub open spec fn goaway_frames(g: Seq<u64>) -> Seq<u8>
    decreases g.len(),
{
    if g.len() == 0 {
        Seq::empty()
    } else {
        goaway_frames(g.drop_last()) + spec_frame_bytes(FRAME_GOAWAY, spec_varint(g.last()))
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# An endpoint MAY send multiple GOAWAY frames indicating different
//# identifiers, but the identifier in each frame MUST NOT be greater
//# than the identifier in any previous frame, since clients might
//# already have retried unprocessed requests on another HTTP connection.
pub open spec fn nonincreasing(g: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < g.len() ==> g[j] <= g[i]
}

/// The bytes the outputs write on stream `id`, in order.
pub open spec fn writes_on(o: Seq<SpecOutput>, id: u64) -> Seq<u8>
    decreases o.len(),
{
    if o.len() == 0 {
        Seq::empty()
    } else {
        writes_on(o.drop_last(), id) + match o.last() {
            SpecOutput::StreamWrite { stream_id, data, .. } => if stream_id == id {
                data
            } else {
                Seq::empty()
            },
            _ => Seq::empty(),
        }
    }
}

/// Our control stream as received: the type varint is 0x00, and its first frame is one SETTINGS
/// frame carrying exactly `our_settings()`.
pub proof fn theorem_ctrl_preamble()
    ensures
        rfc_varint_decode(ctrl_preamble()) == Some((1nat, STREAM_CONTROL)),
        ({
            let p = ctrl_preamble().skip(1);
            let h = spec_frame_header_bytes(
                FRAME_SETTINGS,
                spec_pairs_bytes(our_settings()).len() as u64,
            ).len();
            &&& rfc_frame_header(p) == Some(
                (h, FRAME_SETTINGS, spec_pairs_bytes(our_settings()).len() as u64),
            )
            &&& h + spec_pairs_bytes(our_settings()).len() == p.len()
            &&& rfc_frame_payload(FRAME_SETTINGS, p.skip(h as int)) == Ok::<SpecFrame, u64>(
                SpecFrame::Settings(our_settings()),
            )
        }),
{
    let pl = spec_pairs_bytes(our_settings());
    let body = spec_frame_bytes(FRAME_SETTINGS, pl);
    lemma_settings_bounds();
    lemma_decode_zero();
    lemma_decode_prefix(seq![0u8], body);
    assert(ctrl_preamble() =~= seq![0u8] + body);
    assert(ctrl_preamble().skip(1) =~= body);
    lemma_frame_bytes_roundtrip(FRAME_SETTINGS, pl, Seq::empty());
    assert(body + Seq::<u8>::empty() =~= body);
    let h = spec_frame_header_bytes(FRAME_SETTINGS, pl.len() as u64).len();
    assert(body.skip(h as int) =~= body.subrange(h as int, (h + pl.len()) as int));
    theorem_settings_roundtrip(our_settings());
}

pub(crate) proof fn lemma_settings_bounds()
    ensures
        rfc_settings_valid(our_settings()),
        forall|i: int|
            0 <= i < our_settings().len() ==> (#[trigger] our_settings()[i]).0 <= VARINT_MAX
                && our_settings()[i].1 <= VARINT_MAX,
        spec_pairs_bytes(our_settings()).len() <= VARINT_MAX,
{
    let s = our_settings();
    assert(s.skip(1).skip(1) =~= Seq::<(u64, u64)>::empty());
    reveal_with_fuel(spec_pairs_bytes, 3);
    lemma_varint_len(s[0].0);
    lemma_varint_len(s[0].1);
    lemma_varint_len(s[1].0);
    lemma_varint_len(s[1].1);
}

pub(crate) proof fn lemma_varint_len(v: u64)
    requires
        v <= VARINT_MAX,
    ensures
        spec_varint(v).len() <= 8,
{
    theorem_serialize_matches_rfc(v);
    lemma_frame_header_bounds(spec_varint(v) + spec_varint(0));
    theorem_header_roundtrip(v, 0);
}


} // verus!
