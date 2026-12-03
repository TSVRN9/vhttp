//! Executable helpers: response writing.
use super::*;

verus! {

// =============================================================================
// Executable helpers
// =============================================================================

pub(super) proof fn lemma_added_refl(o: Seq<Output>)
    ensures
        extends(o, o),
        added(o, o) == Seq::<SpecOutput>::empty(),
{
    assert(o.take(o.len() as int) =~= o);
    assert(added(o, o) =~= Seq::<SpecOutput>::empty());
}

pub(super) proof fn lemma_added_push(o0: Seq<Output>, o1: Seq<Output>, x: Output)
    requires
        extends(o0, o1),
    ensures
        extends(o0, o1.push(x)),
        added(o0, o1.push(x)) == added(o0, o1).push(x@),
{
    assert(o1.push(x).take(o0.len() as int) =~= o1.take(o0.len() as int));
    assert(added(o0, o1.push(x)) =~= added(o0, o1).push(x@));
}

pub(super) proof fn lemma_added_trans(o0: Seq<Output>, o1: Seq<Output>, o2: Seq<Output>)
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

pub(super) proof fn lemma_writes_append(a: Seq<SpecOutput>, b: Seq<SpecOutput>, id: u64)
    ensures
        writes_on(a + b, id) == writes_on(a, id) + writes_on(b, id),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(writes_on(a, id) + Seq::empty() =~= writes_on(a, id));
    } else {
        lemma_writes_append(a, b.drop_last(), id);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let w = writes_on(a, id);
        let wb = writes_on(b.drop_last(), id);
        let t = writes_on(b, id).skip(wb.len() as int);
        assert(w + wb + t =~= w + (wb + t));
        assert(writes_on(b, id) =~= wb + t);
    }
}

pub(super) proof fn lemma_writes_none(o: Seq<SpecOutput>, id: u64)
    requires
        forall|i: int| 0 <= i < o.len() ==> ctrl_free(#[trigger] o[i]),
        id == 3,
    ensures
        writes_on(o, id) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        assert(ctrl_free(o[o.len() - 1]));
        assert forall|i: int| 0 <= i < o.drop_last().len() implies ctrl_free(
            #[trigger] o.drop_last()[i],
        ) by {
            assert(o.drop_last()[i] == o[i]);
        }
        lemma_writes_none(o.drop_last(), id);
    }
}

pub(super) proof fn lemma_writes_one(x: SpecOutput, id: u64)
    ensures
        writes_on(seq![x], id) == match x {
            SpecOutput::StreamWrite { stream_id, data, .. } => if stream_id == id {
                data
            } else {
                Seq::empty()
            },
            _ => Seq::empty(),
        },
{
    reveal_with_fuel(writes_on, 2);
    assert(seq![x].drop_last() =~= Seq::<SpecOutput>::empty());
    assert(seq![x].last() == x);
    assert(writes_on(Seq::<SpecOutput>::empty(), id) == Seq::<u8>::empty());
    match x {
        SpecOutput::StreamWrite { data, .. } => {
            assert(Seq::<u8>::empty() + data =~= data);
            assert(Seq::<u8>::empty() + Seq::<u8>::empty() =~= Seq::<u8>::empty());
        },
        _ => {
            assert(Seq::<u8>::empty() + Seq::<u8>::empty() =~= Seq::<u8>::empty());
        },
    }
}

pub(super) fn status_line(status: u16) -> (f: FieldLine)
    requires
        100 <= status <= 599,
    ensures
        f@ == (lit_status(), status_digits(status)),
{
    let mut name: Vec<u8> = Vec::new();
    name.push(58);
    name.push(115);
    name.push(116);
    name.push(97);
    name.push(116);
    name.push(117);
    name.push(115);
    let mut value: Vec<u8> = Vec::new();
    value.push((48 + status / 100) as u8);
    value.push((48 + (status / 10) % 10) as u8);
    value.push((48 + status % 10) as u8);
    proof {
        assert(name@ =~= lit_status());
        assert(value@ =~= status_digits(status));
    }
    FieldLine { name, value }
}

/// Appends copies of `h` into the slots of an exact `out` (design §6.6: no `Vec::push`).
pub(super) fn copy_fields(h: &[FieldLine], out: &mut CapVec<FieldLine>)
    requires
        old(out).wf(),
        old(out)@.len() + h@.len() <= old(out).cap(),
    ensures
        final(out).wf(),
        fields_view(final(out)@) == fields_view(old(out)@) + fields_view(h@),
{
    let ghost o0 = fields_view(out@);
    let mut i: usize = 0;
    while i < h.len()
        invariant
            i <= h@.len(),
            out.wf(),
            out.cap() == old(out).cap(),
            out@.len() == old(out)@.len() + i,
            old(out)@.len() + h@.len() <= old(out).cap(),
            fields_view(out@) == o0 + fields_view(h@.take(i as int)),
        decreases h@.len() - i,
    {
        let f = FieldLine { name: slice_to_vec(h[i].name.as_slice()), value: slice_to_vec(h[i].value.as_slice()) };
        let ghost before = out@;
        out.push(f);
        proof {
            assert(fields_view(h@.take(i + 1)) =~= fields_view(h@.take(i as int)).push(h@[i as int]@));
            assert(fields_view(out@) =~= fields_view(before).push(f@));
        }
        i += 1;
    }
    proof {
        assert(h@.take(h@.len() as int) =~= h@);
    }
}

pub(super) proof fn lemma_fields_size_prefix(f: Fields, k: int)
    requires
        0 <= k <= f.len(),
    ensures
        fields_size(f) >= fields_size(f.take(k)),
    decreases f.len(),
{
    if k < f.len() {
        assert(f.drop_last().take(k) =~= f.take(k));
        lemma_fields_size_prefix(f.drop_last(), k);
    } else {
        assert(f.take(k) =~= f);
    }
}

/// Whether the lines' Σ(name + value + 32) fits the peer's limit; computed without overflow.
pub(super) fn fits_peer_x(fields: &[FieldLine], peer: Option<u64>) -> (r: bool)
    ensures
        r == fits_peer(peer, fields_size(fields_view(fields@))),
{
    let l = match peer {
        None => return true,
        Some(l) => l,
    };
    let ghost fv = fields_view(fields@);
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < fields.len()
        invariant
            i <= fields@.len(),
            fv == fields_view(fields@),
            peer == Some(l),
            acc <= l,
            acc == fields_size(fv.take(i as int)),
        decreases fields@.len() - i,
    {
        let n = fields[i].name.len() as u64;
        let v = fields[i].value.len() as u64;
        proof {
            assert(fv.take(i + 1).drop_last() =~= fv.take(i as int));
            assert(fv.take(i + 1).last() == fields@[i as int]@);
            assert(fields_size(fv.take(i + 1)) == acc + n + v + 32);
        }
        if !(n <= l - acc && v <= l - acc - n && 32 <= l - acc - n - v) {
            proof {
                assert(acc + n + v + 32 > l);
                assert(fields_size(fv.take(i + 1)) > l);
                lemma_fields_size_prefix(fv, i + 1);
                assert(fields_size(fv) > l);
            }
            return false;
        }
        acc = acc + n + v + 32;
        i += 1;
    }
    proof {
        assert(fv.take(fields@.len() as int) =~= fv);
    }
    true
}

/// `write_response`'s bytes: a HEADERS frame of `enc` then the body frames carry `r`.
pub(super) proof fn lemma_write_wire(enc: Seq<u8>, data: Seq<u8>, r: SpecResponse)
    requires
        enc.len() <= VARINT_MAX,
        rfc_decode_field_section(enc) == Ok::<Fields, u64>(resp_fields(r)),
        data == spec_frame_bytes(FRAME_HEADERS, enc) + body_frames(r.body),
    ensures
        response_wire(data, r),
{
    hide(rfc_decode_field_section);
    hide(body_frames);
    let b = body_frames(r.body);
    lemma_frame_bytes_roundtrip(FRAME_HEADERS, enc, b);
    let h = spec_frame_header_bytes(FRAME_HEADERS, enc.len() as u64).len();
    assert(data.skip((h + enc.len()) as int) =~= b);
}

/// `write_response`'s one output.
pub(super) proof fn lemma_one_write(o0: Seq<Output>, out: Seq<Output>, w: Output, id: u64, r: SpecResponse)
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

/// The input path's 421 (D10): HEADERS, the section prefix `00 00`, then `:status 421` as an indexed line of static
/// entry 69 (`FF 06`).
pub(super) const ANSWER_421: [u8; 6] = [0x01, 0x04, 0x00, 0x00, 0xFF, 0x06];
/// The input path's 501 (D10): HEADERS, `00 00`, then a literal line naming static entry 24 (`:status`, `5F 09`) with
/// the raw 3-byte value "501".
pub(super) const ANSWER_501: [u8; 10] = [0x01, 0x08, 0x00, 0x00, 0x5F, 0x09, 0x03, 0x35, 0x30, 0x31];

/// A zero first byte is the prefix integer 0 in one byte.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zero_prefix(n: u8, b: Seq<u8>)
    requires
        7 <= n <= 8,
        b.len() > 0,
        b[0] == 0u8,
    ensures
        rfc_prefix_int(n, b) == (PrefixIntSpec::Value { value: 0, consumed: 1 }),
{
    lemma2_to64();
}

/// The prefix `00 00` (Required Insert Count 0, Base 0) then one line `l` of `:status` decodes to an empty response's
/// fields.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_line_section(l: Seq<u8>, status: u16)
    requires
        l.len() > 0,
        rfc_field_line(l) == Some(((lit_status(), status_digits(status)), l.len())),
    ensures
        rfc_decode_field_section(seq![0u8, 0u8] + l) == Ok::<Fields, u64>(resp_fields(empty_response(status))),
{
    hide(rfc_field_line);
    hide(rfc_prefix_int);
    let f = (lit_status(), status_digits(status));
    let b = seq![0u8, 0u8] + l;
    let rest = b.skip(1);
    assert(b[0] == 0u8);
    assert(rest[0] == 0u8);
    assert(rest.skip(1) =~= l);
    lemma_zero_prefix(8, b);
    lemma_zero_prefix(7, rest);
    assert(0u8 & 0x80u8 == 0u8) by (bit_vector);
    assert(l.skip(l.len() as int) =~= Seq::<u8>::empty());
    reveal_with_fuel(rfc_field_lines, 2);
    assert(rfc_field_lines(l) == Some(seq![f] + Seq::<(Seq<u8>, Seq<u8>)>::empty()));
    assert(seq![f] + Seq::<(Seq<u8>, Seq<u8>)>::empty() =~= resp_fields(empty_response(status)));
}

/// An empty response's section, `:status` and its 3 digits, is 7 + 3 + 32 = 42 bytes.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_status_size(status: u16)
    ensures
        fields_size(resp_fields(empty_response(status))) == 42,
{
    let r = resp_fields(empty_response(status));
    assert(r =~= seq![(lit_status(), status_digits(status))]);
    assert(r.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    reveal_with_fuel(fields_size, 2);
}

/// The indexed line of static entry 69.
pub(super) open spec fn line_421() -> Seq<u8> {
    seq![0xFFu8, 0x06u8]
}

/// The literal line naming static entry 24 with the raw value "501".
pub(super) open spec fn line_501() -> Seq<u8> {
    seq![0x5Fu8, 0x09u8, 0x03u8, 0x35u8, 0x30u8, 0x31u8]
}

/// `ANSWER_421` and `ANSWER_501` are HEADERS frames (type 1, a one-byte length) of the prefix `00 00` and the line.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_answer_bytes()
    ensures
        ANSWER_421@ == seq![1u8, 4u8] + (seq![0u8, 0u8] + line_421()),
        ANSWER_501@ == seq![1u8, 8u8] + (seq![0u8, 0u8] + line_501()),
{
    assert(ANSWER_421@ =~= seq![1u8, 4u8] + (seq![0u8, 0u8] + line_421()));
    assert(ANSWER_501@ =~= seq![1u8, 8u8] + (seq![0u8, 0u8] + line_501()));
}

/// Static entry 69 is `:status 421`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_entry_69()
    ensures
        spec_static_entry(69) == Some((lit_status(), status_digits(421))),
{
    assert(spec_static_entry(69) == Some((lit_status(), status_digits(421)))) by (compute_only);
}

/// Static entry 24 is `:status 103`, so a name reference to it names `:status`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_entry_24()
    ensures
        spec_static_entry(24) == Some((lit_status(), seq![49u8, 48u8, 51u8])),
{
    assert(spec_static_entry(24) == Some((lit_status(), seq![49u8, 48u8, 51u8]))) by (compute_only);
}

/// The indexed line `FF 06` (static entry 69: 63 in the 6-bit prefix, then the continuation 6) decodes to
/// `:status 421` (RFC 9204 §4.5.2).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_line_421()
    ensures
        line_421().len() == 2,
        rfc_field_line(line_421()) == Some(((lit_status(), status_digits(421)), line_421().len())),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    lemma2_to64();
    lemma_entry_69();
    assert(0xffu8 >> 2u8 == 63u8) by (bit_vector);
    assert(0xc0u8 | 63u8 == 0xFFu8) by (bit_vector);
    assert(spec_prefix_int_bytes(6, 0xc0, 69) =~= line_421());
    theorem_prefix_int_roundtrip(6, 0xc0, 69);
    assert(0xFFu8 & 0x80u8 != 0u8) by (bit_vector);
    assert(0xFFu8 & 0x40u8 != 0u8) by (bit_vector);
}

/// The raw string `03 '501'` (length 3 in the 7-bit prefix, no Huffman) decodes to "501" (RFC 9204 §4.1.2).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_value_501()
    ensures
        spec_prefix_int_bytes(7, 0x00, 3) + status_digits(501) == seq![0x03u8, 0x35u8, 0x30u8, 0x31u8],
        rfc_string(7, seq![0x03u8, 0x35u8, 0x30u8, 0x31u8]) == Some((status_digits(501), 4nat)),
{
    hide(rfc_prefix_int);
    lemma2_to64();
    let v = status_digits(501);
    assert(v =~= seq![53u8, 48u8, 49u8]);
    assert(0xffu8 >> 1u8 == 127u8) by (bit_vector);
    assert(0x00u8 | 3u8 == 0x03u8) by (bit_vector);
    let q = spec_prefix_int_bytes(7, 0x00, 3) + v;
    assert(q =~= seq![0x03u8, 0x35u8, 0x30u8, 0x31u8]);
    theorem_prefix_int_roundtrip(7, 0x00, 3);
    lemma_prefix_int_append(7, spec_prefix_int_bytes(7, 0x00, 3), v);
    assert(q.subrange(1, 4) =~= v);
    assert((3u8 >> 7u8) & 1u8 == 0u8) by (bit_vector);
}

/// The literal line `5F 09 03 '501'` (a name reference to static entry 24: 15 in the 4-bit prefix, then the
/// continuation 9; then the value) decodes to `:status 501` (RFC 9204 §4.5.4).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_line_501()
    ensures
        line_501().len() == 6,
        rfc_field_line(line_501()) == Some(((lit_status(), status_digits(501)), line_501().len())),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_string);
    lemma2_to64();
    lemma_entry_24();
    lemma_value_501();
    assert(0xffu8 >> 4u8 == 15u8) by (bit_vector);
    assert(0x50u8 | 15u8 == 0x5Fu8) by (bit_vector);
    let p = spec_prefix_int_bytes(4, 0x50, 24);
    let q = seq![0x03u8, 0x35u8, 0x30u8, 0x31u8];
    assert(p =~= seq![0x5Fu8, 0x09u8]);
    let l = p + q;
    theorem_prefix_int_roundtrip(4, 0x50, 24);
    lemma_prefix_int_append(4, p, q);
    assert(l[0] == 0x5Fu8);
    assert(l.skip(2) =~= q);
    assert(0x5Fu8 & 0x80u8 == 0u8) by (bit_vector);
    assert(0x5Fu8 & 0x40u8 != 0u8) by (bit_vector);
    assert(0x5Fu8 & 0x10u8 != 0u8) by (bit_vector);
    assert(l =~= line_501());
}

/// A HEADERS frame (type 1, a one-byte length `n`) of the prefix `00 00` and one `:status` line `l`, and no DATA: its
/// header parses to `(2, HEADERS, n)`, its section decodes (RFC 9204) to that one line, and it carries the empty
/// response (`response_wire`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_short_wire(l: Seq<u8>, n: u8, data: Seq<u8>, status: u16)
    requires
        l.len() > 0,
        rfc_field_line(l) == Some(((lit_status(), status_digits(status)), l.len())),
        l.len() + 2 == n <= 63,
        data == seq![1u8, n] + (seq![0u8, 0u8] + l),
    ensures
        data.len() == 2 + n,
        rfc_frame_header(data) == Some((2nat, FRAME_HEADERS, n as u64)),
        rfc_decode_field_section(data.subrange(2, 2 + n)) == Ok::<Fields, u64>(
            seq![(lit_status(), status_digits(status))],
        ),
        response_wire(data, empty_response(status)),
{
    hide(rfc_field_line);
    hide(rfc_decode_field_section);
    hide(response_wire);
    let enc = seq![0u8, 0u8] + l;
    lemma_one_line_section(l, status);
    lemma_serialize_bytes::<true>(FRAME_HEADERS);
    lemma_serialize_bytes::<true>(n as u64);
    assert(spec_frame_bytes(FRAME_HEADERS, enc) + body_frames(Seq::empty()) =~= data);
    lemma_frame_bytes_roundtrip(FRAME_HEADERS, enc, Seq::empty());
    assert(spec_frame_bytes(FRAME_HEADERS, enc).add(Seq::empty()) =~= data);
    assert(data.subrange(2, 2 + n) =~= enc);
    assert(resp_fields(empty_response(status)) =~= seq![(lit_status(), status_digits(status))]);
    lemma_write_wire(enc, data, empty_response(status));
}

/// What a peer receives as `ANSWER_421`: a HEADERS frame (header `01 04`) whose 4-byte field section decodes, by the
/// RFC 9204 model, to exactly `[(":status", "421")]`, and no DATA, so it carries the empty 421 (`response_wire`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_answer_421()
    ensures
        ANSWER_421@.len() == 6,
        rfc_frame_header(ANSWER_421@) == Some((2nat, FRAME_HEADERS, 4u64)),
        rfc_decode_field_section(ANSWER_421@.subrange(2, 6)) == Ok::<Fields, u64>(
            seq![(lit_status(), seq![0x34u8, 0x32u8, 0x31u8])],
        ),
        response_wire(ANSWER_421@, empty_response(421)),
{
    hide(rfc_field_line);
    hide(rfc_decode_field_section);
    hide(rfc_frame_header);
    hide(response_wire);
    hide(line_421);
    lemma_line_421();
    lemma_answer_bytes();
    lemma_short_wire(line_421(), 4, ANSWER_421@, 421);
    assert(status_digits(421) =~= seq![0x34u8, 0x32u8, 0x31u8]);
}

/// What a peer receives as `ANSWER_501`: a HEADERS frame (header `01 08`) whose 8-byte field section decodes, by the
/// RFC 9204 model, to exactly `[(":status", "501")]`, and no DATA, so it carries the empty 501 (`response_wire`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_answer_501()
    ensures
        ANSWER_501@.len() == 10,
        rfc_frame_header(ANSWER_501@) == Some((2nat, FRAME_HEADERS, 8u64)),
        rfc_decode_field_section(ANSWER_501@.subrange(2, 10)) == Ok::<Fields, u64>(
            seq![(lit_status(), seq![0x35u8, 0x30u8, 0x31u8])],
        ),
        response_wire(ANSWER_501@, empty_response(501)),
{
    hide(rfc_field_line);
    hide(rfc_decode_field_section);
    hide(rfc_frame_header);
    hide(response_wire);
    hide(line_501);
    lemma_line_501();
    lemma_answer_bytes();
    lemma_short_wire(line_501(), 8, ANSWER_501@, 501);
    assert(status_digits(501) =~= seq![0x35u8, 0x30u8, 0x31u8]);
}

/// Writes `r` on `id` with FIN, `:status` first. `false` (nothing written): the field section
/// exceeds the peer's limit, or a frame would be too long to encode.
#[verifier::spinoff_prover]
pub(super) fn write_response(id: u64, r: &Response, peer: Option<u64>, out: &mut Vec<Output>) -> (ok: bool)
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
