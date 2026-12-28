//! A GET of the good run, byte by byte, and its answer: what `http_good` asks of the two.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma2_to64;

#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::handler::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_requests::lit_head_method;
#[cfg(verus_keep_ghost)]
use loader::load::names::covers;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::*;
#[cfg(verus_keep_ghost)]
use h3::frame::*;
#[cfg(verus_keep_ghost)]
use h3::message::*;
#[cfg(verus_keep_ghost)]
use h3::qpack::field_section::*;
#[cfg(verus_keep_ghost)]
use h3::qpack::int::*;
#[cfg(verus_keep_ghost)]
use h3::qpack::static_table::spec_static_entry;
#[cfg(verus_keep_ghost)]
use h3::request::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

/// `GET https://a/`: a HEADERS frame (RFC 9114 §7.2.2) of 8 bytes: the section prefix (RFC 9204 §4.5.1), static entries 17
/// (`:method GET`) and 23 (`:scheme https`), the name of entry 0 (`:authority`) with the value `a`, and entry 1 (`:path /`).
pub open spec fn get_bytes() -> Seq<u8> {
    seq![0x01u8, 0x08] + get_section()
}

pub open spec fn get_section() -> Seq<u8> {
    seq![0x00u8, 0x00] + get_lines(0)
}

/// The section's lines from number `i` on.
pub open spec fn get_lines(i: int) -> Seq<u8> {
    seq![0xD1u8, 0xD7, 0x50, 0x01, 0x61, 0xC1].skip(if i <= 2 { i } else if i == 3 { 5 } else { 6 })
}

/// The answer: static entries 25 (`:status 200`) and 53 (`content-type text/plain`), and the page in a DATA frame.
pub open spec fn page_bytes() -> Seq<u8> {
    seq![0x01u8, 0x04] + page_section() + body_frames(RESPONSE_BODY@)
}

pub open spec fn page_section() -> Seq<u8> {
    seq![0x00u8, 0x00, 0xD9, 0xF5]
}

pub open spec fn get_fields() -> Fields {
    seq![(lit_method(), lit_get()), (lit_scheme(), lit_https()), (lit_authority(), seq![0x61u8]), (lit_path(), seq![0x2Fu8])]
}

pub open spec fn lit_get() -> Seq<u8> {
    seq![71u8, 69, 84]
}

pub open spec fn get_request() -> SpecRequest {
    SpecRequest { method: lit_get(), scheme: lit_https(), authority: seq![0x61u8], path: seq![0x2Fu8], headers: Seq::empty() }
}

proof fn lemma_names_entries()
    ensures
        spec_static_entry(0) == Some((lit_authority(), Seq::<u8>::empty())),
        spec_static_entry(1) == Some((lit_path(), seq![0x2Fu8])),
{
    assert((spec_static_entry(0)->0).0 =~= lit_authority() && (spec_static_entry(0)->0).1 =~= Seq::<u8>::empty());
    assert((spec_static_entry(1)->0).0 =~= lit_path() && (spec_static_entry(1)->0).1 =~= seq![0x2Fu8]);
}

proof fn lemma_get_entries()
    ensures
        spec_static_entry(17) == Some((lit_method(), lit_get())),
        spec_static_entry(23) == Some((lit_scheme(), lit_https())),
{
    assert((spec_static_entry(17)->0).0 =~= lit_method() && (spec_static_entry(17)->0).1 =~= lit_get());
    assert((spec_static_entry(23)->0).0 =~= lit_scheme() && (spec_static_entry(23)->0).1 =~= lit_https());
}

proof fn lemma_page_entries()
    ensures
        spec_static_entry(25) == Some((lit_status(), status_digits(200))),
        spec_static_entry(53) == Some((CT_NAME@, CT_VALUE@)),
{
    assert((spec_static_entry(25)->0).0 =~= lit_status() && (spec_static_entry(25)->0).1 =~= status_digits(200));
    assert((spec_static_entry(53)->0).0 =~= CT_NAME@ && (spec_static_entry(53)->0).1 =~= CT_VALUE@);
}

/// A frame header of two one-byte integers.
proof fn lemma_small_header(b: Seq<u8>)
    requires
        b.len() >= 2,
        b[0] < 64 && b[1] < 64,
    ensures
        rfc_frame_header(b) == Some((2nat, b[0] as u64, b[1] as u64)),
{
    let (x, y) = (b[0], b[1]);
    assert(x >> 6 == 0 && (x & 0x3f) == x && y >> 6 == 0 && (y & 0x3f) == y && 1u8 << 0u8 == 1) by (bit_vector)
        requires
            x < 64 && y < 64,
    ;
    assert(b.skip(1)[0] == y);
    assert(b.subrange(1, 1) =~= Seq::<u8>::empty());
    assert(b.skip(1).subrange(1, 1) =~= Seq::<u8>::empty());
}

/// An indexed line of the static table with a one-byte index (RFC 9204 §4.5.2).
proof fn lemma_indexed(b: Seq<u8>, i: nat, f: (Seq<u8>, Seq<u8>))
    requires
        b.len() > 0,
        b[0] == 0xC0 + i && i < 63,
        spec_static_entry(i) == Some(f),
    ensures
        rfc_field_line(b) == Some((f, 1nat)),
{
    hide(spec_static_entry);
    hide(rfc_string);
    lemma2_to64();
    let x = b[0];
    assert(x & 0x80u8 != 0 && x & 0x40u8 != 0 && x % 64 == x - 0xC0) by (bit_vector)
        requires
            0xC0 <= x < 0xFF,
    ;
}

/// `:authority a` (RFC 9204 §4.5.4).
proof fn lemma_authority_line()
    ensures
        rfc_field_line(get_lines(2)) == Some(((lit_authority(), seq![0x61u8]), 3nat)),
{
    hide(spec_static_entry);
    lemma2_to64();
    lemma_names_entries();
    lemma_get_entries();
    let b = get_lines(2);
    assert(b =~= seq![0x50u8, 0x01, 0x61, 0xC1]);
    assert(0x50u8 & 0x80u8 == 0 && 0x50u8 & 0x40u8 != 0 && 0x50u8 & 0x10u8 != 0) by (bit_vector);
    let v = b.skip(1);
    assert(v =~= seq![0x01u8, 0x61, 0xC1]);
    assert((0x01u8 >> 7u8) & 1u8 == 0) by (bit_vector);
    assert(rfc_prefix_int(7, v) == PrefixIntSpec::Value { value: 1, consumed: 1 });
    assert(v.subrange(1, 2) =~= seq![0x61u8]);
    assert(rfc_prefix_int(4, b) == PrefixIntSpec::Value { value: 0, consumed: 1 });
}

/// One step of the bounded decoder.
proof fn lemma_line_step(b: Seq<u8>, left: u64, f: (Seq<u8>, Seq<u8>), c: nat, rest: Fields)
    requires
        b.len() > 0,
        rfc_field_line(b) == Some((f, c)),
        field_line_size(f) <= left,
        rfc_field_lines_bounded(b.skip(c as int), (left - field_line_size(f)) as u64) == Ok::<Fields, BoundedError>(rest),
    ensures
        rfc_field_lines_bounded(b, left) == Ok::<Fields, BoundedError>(seq![f] + rest),
{
    hide(rfc_field_line);
}

/// Both integers of the section prefix are 0.
proof fn lemma_prefix(b: Seq<u8>)
    requires
        b.len() >= 2,
        b[0] == 0 && b[1] == 0,
    ensures
        rfc_prefix_int(8, b) == (PrefixIntSpec::Value { value: 0, consumed: 1 }),
        rfc_prefix_int(7, b.skip(1)) == (PrefixIntSpec::Value { value: 0, consumed: 1 }),
        b.skip(1)[0] & 0x80u8 == 0,
{
    lemma2_to64();
    assert(0u8 & 0x80u8 == 0) by (bit_vector);
}

proof fn lemma_get_decodes()
    ensures
        rfc_decode_field_section_bounded(get_section(), h3::limits::MAX_FIELD_SECTION_SIZE) == Ok::<Fields, BoundedError>(get_fields()),
{
    hide(rfc_field_line);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    let b = get_section();
    lemma_prefix(b);
    assert(b.skip(2) =~= get_lines(0));
    lemma_get_lines(h3::limits::MAX_FIELD_SECTION_SIZE);
}

proof fn lemma_get_lines(n: u64)
    requires
        n >= 1000,
    ensures
        rfc_field_lines_bounded(get_lines(0), n) == Ok::<Fields, BoundedError>(get_fields()),
{
    hide(rfc_field_line);
    hide(rfc_field_lines_bounded);
    hide(spec_static_entry);
    lemma_names_entries();
    lemma_get_entries();
    let f = get_fields();
    let e = Seq::<(Seq<u8>, Seq<u8>)>::empty();
    let n1 = (n - field_line_size(f[0])) as u64;
    let n2 = (n1 - field_line_size(f[1])) as u64;
    let n3 = (n2 - field_line_size(f[2])) as u64;
    let n4 = (n3 - field_line_size(f[3])) as u64;
    assert(get_lines(0).skip(1) =~= get_lines(1));
    assert(get_lines(1).skip(1) =~= get_lines(2));
    assert(get_lines(2).skip(3) =~= get_lines(3));
    assert(get_lines(3).skip(1) =~= get_lines(4));
    assert(rfc_field_lines_bounded(get_lines(4), n4) == Ok::<Fields, BoundedError>(e)) by {
        reveal(rfc_field_lines_bounded);
        assert(get_lines(4).len() == 0);
    }
    lemma_indexed(get_lines(3), 1, f[3]);
    lemma_line_step(get_lines(3), n3, f[3], 1, e);
    lemma_authority_line();
    lemma_line_step(get_lines(2), n2, f[2], 3, seq![f[3]] + e);
    lemma_indexed(get_lines(1), 23, f[1]);
    lemma_line_step(get_lines(1), n1, f[1], 1, seq![f[2]] + (seq![f[3]] + e));
    lemma_indexed(get_lines(0), 17, f[0]);
    lemma_line_step(get_lines(0), n, f[0], 1, seq![f[1]] + (seq![f[2]] + (seq![f[3]] + e)));
    assert(seq![f[0]] + (seq![f[1]] + (seq![f[2]] + (seq![f[3]] + e))) =~= f);
}

/// The names of the request's lines tell themselves apart by length and first letter.
proof fn lemma_names()
    ensures
        lit_method().len() == 7 && lit_method()[1] == 109,
        lit_scheme().len() == 7 && lit_scheme()[1] == 115,
        lit_authority().len() == 10 && lit_authority()[1] == 97,
        lit_path().len() == 5,
        forall|i: int| 0 <= i < 4 ==> is_pseudo((#[trigger] get_fields()[i]).0) && request_pseudo(get_fields()[i].0),
        lit_host()[0] != 58 && lit_content_length()[0] != 58 && lit_te()[0] != 58,
        lit_host().len() > 0 && lit_content_length().len() > 0 && lit_te().len() > 0,
        forall|n: Seq<u8>| is_pseudo(n) ==> !#[trigger] conn_specific(n),
{
}

proof fn lemma_get_found(name: Seq<u8>, i: int)
    requires
        0 <= i < 4 && name == get_fields()[i].0 || i == 4 && !is_pseudo(name),
    ensures
        lookup(get_fields(), name) == if i < 4 { Some(get_fields()[i].1) } else { None },
        count_name(get_fields(), name) <= 1,
{
    lemma_names();
    let f = get_fields();
    reveal_with_fuel(find_name, 5);
    reveal_with_fuel(count_name, 5);
    assert(f.drop_last().last() == f[2]);
    assert(f.drop_last().drop_last().last() == f[1]);
    assert(f.drop_last().drop_last().drop_last().last() == f[0]);
}

proof fn lemma_get_common()
    ensures
        common_ok(get_fields()),
        rfc_content_length(get_fields()) is None,
{
    lemma_names();
    lemma_get_found(lit_method(), 0);
    lemma_get_found(lit_scheme(), 1);
    lemma_get_found(lit_authority(), 2);
    lemma_get_found(lit_path(), 3);
    lemma_get_found(lit_host(), 4);
    lemma_get_found(lit_content_length(), 4);
    let f = get_fields();
    assert forall|i: int| 0 <= i < f.len() implies valid_field_value((#[trigger] f[i]).1) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
}

proof fn lemma_get_valid()
    ensures
        rfc_validate_request(get_fields()) == Ok::<SpecRequestHead, u64>(SpecRequestHead::Request(get_request())),
        rfc_content_length(get_fields()) is None,
{
    hide(common_ok);
    hide(lookup);
    lemma_names();
    lemma_get_common();
    lemma_get_found(lit_method(), 0);
    lemma_get_found(lit_scheme(), 1);
    lemma_get_found(lit_authority(), 2);
    lemma_get_found(lit_path(), 3);
    lemma_get_found(lit_host(), 4);
    lemma_token(lit_get());
    h3::message::lemma_path_chars(seq![0x2Fu8]);
    h3::message::lemma_uri_examples();
    assert(lit_get() != lit_connect()) by { assert(lit_connect().len() == 7); }
    let f = get_fields();
    reveal_with_fuel(request_headers, 5);
    assert(f.drop_last().last() == f[2]);
    assert(f.drop_last().drop_last().last() == f[1]);
    assert(f.drop_last().drop_last().drop_last().last() == f[0]);
    assert(request_headers(f) == Seq::<(Seq<u8>, Seq<u8>)>::empty());
}

/// The request's bytes hold the GET, and end without an error.
pub proof fn lemma_get(fin: bool)
    ensures
        rfc_request_stream(get_bytes(), fin).0.len() > 0,
        rfc_request_stream(get_bytes(), fin).0[0] == SpecReqEvent::Head(SpecRequestHead::Request(get_request())),
        rfc_request_stream(get_bytes(), fin).1 is None,
{
    hide(rfc_decode_field_section_bounded);
    hide(rfc_validate_request);
    hide(rfc_content_length);
    let b = get_bytes();
    lemma_small_header(b);
    lemma_get_decodes();
    lemma_get_valid();
    let p = b.skip(2);
    assert(p.take(8) =~= get_section());
    assert(p.skip(8) =~= Seq::<u8>::empty());
    let ev = SpecReqEvent::Head(SpecRequestHead::Request(get_request()));
    let acc = Seq::<SpecReqEvent>::empty().push(ev);
    let ph = Phase::Body { cl_left: None };
    assert(rfc_headers(Phase::AwaitHeaders, p.take(8)) == Ok::<(SpecReqEvent, Phase), ReqError>((ev, ph)));
    assert(rfc_frame_header(Seq::<u8>::empty()) is None);
    assert(rfc_req(Seq::<u8>::empty(), ph, acc, fin) == if fin { rfc_end(ph, acc) } else { (acc, h3::request::cut(fin)) });
    assert(rfc_req(b, Phase::AwaitHeaders, Seq::empty(), fin) == rfc_req(p.skip(8), ph, acc, fin));
}

/// The same HEADERS frame a second time is a trailer section with pseudo-header fields (RFC 9114 §4.3): the request is malformed, and its head is
/// whole.
pub proof fn lemma_get_twice()
    ensures
        rfc_request_stream(get_bytes() + get_bytes(), false).0.len() > 0,
        rfc_request_stream(get_bytes() + get_bytes(), false).0[0] == SpecReqEvent::Head(SpecRequestHead::Request(get_request())),
        rfc_request_stream(get_bytes() + get_bytes(), false).1 == Some(ReqError::Stream(h3::codes::H3_MESSAGE_ERROR)),
{
    hide(rfc_decode_field_section_bounded);
    hide(rfc_validate_request);
    hide(rfc_content_length);
    let g = get_bytes();
    let b = g + g;
    lemma_small_header(b);
    lemma_small_header(g);
    lemma_get_decodes();
    lemma_get_valid();
    lemma_names();
    let p = b.skip(2);
    assert(p.take(8) =~= get_section());
    assert(p.skip(8) =~= g);
    let q = g.skip(2);
    assert(q.take(8) =~= get_section());
    let ev = SpecReqEvent::Head(SpecRequestHead::Request(get_request()));
    let acc = Seq::<SpecReqEvent>::empty().push(ev);
    let ph = Phase::Body { cl_left: None };
    assert(rfc_headers(Phase::AwaitHeaders, p.take(8)) == Ok::<(SpecReqEvent, Phase), ReqError>((ev, ph)));
    assert(!rfc_validate_trailers(get_fields())) by { assert(is_pseudo(get_fields()[0].0)); }
    assert(rfc_headers(ph, q.take(8)) == Err::<(SpecReqEvent, Phase), ReqError>(ReqError::Stream(h3::codes::H3_MESSAGE_ERROR)));
    assert(rfc_req(g, ph, acc, false) == (acc, Some(ReqError::Stream(h3::codes::H3_MESSAGE_ERROR))));
    assert(rfc_req(b, Phase::AwaitHeaders, Seq::empty(), false) == rfc_req(p.skip(8), ph, acc, false));
}

/// The client's control stream so far, its type and an empty SETTINGS frame, is no error.
pub proof fn lemma_ctrl_calm(t: h3::api_spec::h3_refused::RfcH3Trace, c: u64)
    requires
        t.uni[2] == c_ctrl(),
        forall|id: u64| #[trigger] t.uni.contains_key(id) ==> id == 2,
    ensures
        !h3::api_spec::h3_refused::rfc_h3_close(t, 2, false, c),
{
    let b = c_ctrl();
    let s = b.skip(1);
    let st = h3::uni::ctrl_init();
    assert(0u8 >> 6 == 0 && (0u8 & 0x3f) == 0 && 1u8 << 0u8 == 1) by (bit_vector);
    assert(b.subrange(1, 1) =~= Seq::<u8>::empty());
    assert(s =~= seq![0x04u8, 0x00]);
    lemma_small_header(s);
    assert(s.subrange(2, 2) =~= Seq::<u8>::empty());
    assert(s.skip(2) =~= Seq::<u8>::empty());
    assert(rfc_frame_header(Seq::<u8>::empty()) is None);
    assert(h3::uni::rfc_control(Seq::<u8>::empty(), h3::uni::CtrlState { settings: true, max_push_id: None, goaway: None }, false).1 is None);
    assert(h3::uni::rfc_control(s, st, false).1 is None);
}

/// The page is served to it by a server whose certificate names `a`.
proof fn lemma_get_page(cfg: SpecConfig)
    requires
        covers(cert_names(cfg), seq![0x61u8]),
    ensures
        reply(cfg, SpecRequestHead::Request(get_request())) == page(),
{
    assert(eq_ci(lit_https(), lit_https()));
    assert(lit_get() =~= M_GET@);
    lemma_methods();
    let q = get_request();
    assert(static_status(q) == 200) by {
        reveal_with_fuel(find_name, 1);
    }
    assert(lit_head_method().len() == 4);
}

pub open spec fn page() -> h3::message::SpecResponse {
    h3::message::SpecResponse { status: 200, headers: seq![(CT_NAME@, CT_VALUE@)], body: RESPONSE_BODY@ }
}

proof fn lemma_page_decodes()
    ensures
        rfc_decode_field_section(page_section()) == Ok::<Fields, u64>(resp_fields(page())),
{
    hide(rfc_field_line);
    hide(rfc_prefix_int);
    hide(rfc_field_lines);
    hide(spec_static_entry);
    let b = page_section();
    let f = resp_fields(page());
    let e = Seq::<(Seq<u8>, Seq<u8>)>::empty();
    lemma_prefix(b);
    lemma_page_entries();
    let x = b.skip(1).skip(1);
    assert(x =~= seq![0xD9u8, 0xF5]);
    lemma_indexed(x, 25, f[0]);
    lemma_indexed(x.skip(1), 53, f[1]);
    assert(rfc_field_lines(x) == Some(f)) by {
        reveal_with_fuel(rfc_field_lines, 3);
        assert(x.skip(1).skip(1).len() == 0);
        assert(seq![f[0]] + (seq![f[1]] + e) =~= f);
    }
}

proof fn lemma_page()
    ensures
        response_wire(page_bytes(), page()),
{
    hide(rfc_decode_field_section);
    hide(resp_fields);
    let d = page_bytes();
    let w = body_frames(RESPONSE_BODY@);
    lemma_small_header(d);
    lemma_page_decodes();
    assert(d.subrange(2, 6) =~= page_section());
    assert(d.skip(6) =~= w);
    theorem_header_roundtrip(h3::codes::FRAME_DATA, 36);
    lemma_header_short(spec_frame_header_bytes(h3::codes::FRAME_DATA, 36));
    lemma_page_size();
}

proof fn lemma_header_short(b: Seq<u8>)
    requires
        rfc_frame_header(b) matches Some((n, _, _)) && n == b.len(),
    ensures
        b.len() <= 16,
{
    lemma_frame_header_bounds(b);
}

proof fn lemma_page_size()
    ensures
        fields_size(resp_fields(page())) >= 64,
{
    reveal_with_fuel(fields_size, 3);
}

/// `http_good` holds of the GET and its page: the run needs nothing of HTTP/3 but a certificate that names `a`.
pub proof fn lemma_http_good(r: Run)
    requires
        r.req == get_bytes(),
        r.resp == page_bytes(),
        covers(cert_names(r.cfg), seq![0x61u8]),
    ensures
        http_good(r),
{
    hide(rfc_request_stream);
    hide(reply);
    hide(response_wire);
    reveal(http_good);
    lemma_get(false);
    lemma_get(true);
    lemma_get_page(r.cfg);
    lemma_page();
}

} // verus!
