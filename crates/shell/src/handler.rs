//! The request handler (design §9.2): what answers a request. The shipped default is the verified `StaticHandler`
//! (fill SH-*); a user-supplied handler is the user's program, outside this program's theorem, so the trait states
//! only its cost: the server's guarantee covers what it does with whatever response the handler returns.
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]  // the bound on a section's lines, read by the cost proof only
use byteq::chunks::MAX_LINES;
use h3::head::SecRequest;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use h3::conn::lit_head_method;
use h3::message::Response;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::message::{count_name, find_name, lit_connect, lit_cookie, lit_method, lookup, request_headers, rfc_validate_request};
#[allow(unused_imports)]
use h3::message::{SpecRequest, SpecRequestHead, SpecResponse};
use h3::qpack::field_section::FieldLine;
use h3::qpack::section::Section;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use loader::load::names::{covers, lemma_covers_len};
use loader::load::names::{Names, MAX_AUTHORITY};
use vstd::slice::slice_to_vec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::spec_responses::{fields_size, resp_fields};
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::{lemma_line_size, m_answer, m_handler};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::sized;

verus! {

/// What one `respond` may tick (§7.5: set with headroom; a fill may lower it, never raise it without a ruling). The
/// response's bytes are charged where they are sent (`send_response`, `O(d_resp + log n)`).
pub closed spec fn c_resp() -> nat {
    0x1_0000
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-2.3
//# At a minimum, a recipient MUST be able to parse and process protocol element lengths that are at least as
//# long as the values that it generates for those same protocol elements in other messages.
/// `c_resp`'s value, and a response's section is within the size h3 accepts in a request.
pub proof fn lemma_c_resp_value()
    ensures
        c_resp() == 0x1_0000,
        RESP_MAX <= h3::limits::MAX_FIELD_SECTION_SIZE,
{
}

/// The largest response a handler returns, its field section's decoded size and its body (rule 7: `send_response`'s
/// cost is in the response's bytes, so a unit's cost needs them bounded).
pub const RESP_MAX: u64 = 0x400;

/// A response's bytes, as `QuicServerApi::send_response`'s cost counts them.
pub open spec fn resp_size(r: Response) -> int {
    fields_size(resp_fields(r@)) + r.body@.len()
}

pub trait Handler {
    /// The response to `req` (the head h3 delivers, `Output::Request`'s); no functional ensures (a user handler is the
    /// user's program, §9.2), only its cost and its size.
    fn respond(&mut self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        requires
            req.wf(),
            old(b).n() >= c_resp(),
        ensures
            old(b).n() - final(b).n() <= c_resp(),
            resp_size(r) <= RESP_MAX,
            sized() ==> final(b).asked() <= old(b).asked() + m_handler(),
    ;
}

// Names and values are arrays of characters, not `b".."`: Verus knows nothing of what such a literal holds, so that no proof
// could tell `M_HEAD` from `M_GET`, or say that a request h3 decodes is a GET.
/// The shipped response's body, header name and header value (today's `crates/server` `response()`).
pub const RESPONSE_BODY: &'static [u8; 36] = b"hello from a verified HTTP/3 server\n";

pub const CT_NAME: &'static [u8; 12] = &[b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b't', b'y', b'p', b'e'];

pub const CT_VALUE: &'static [u8; 10] = &[b't', b'e', b'x', b't', b'/', b'p', b'l', b'a', b'i', b'n'];

/// The methods RFC 9110 §9.3 defines, in its order. `StaticHandler` serves the first two.
pub const M_GET: &'static [u8; 3] = &[b'G', b'E', b'T'];

pub const M_HEAD: &'static [u8; 4] = &[b'H', b'E', b'A', b'D'];

pub const M_POST: &'static [u8; 4] = &[b'P', b'O', b'S', b'T'];

pub const M_PUT: &'static [u8; 3] = &[b'P', b'U', b'T'];

pub const M_DELETE: &'static [u8; 6] = &[b'D', b'E', b'L', b'E', b'T', b'E'];

pub const M_CONNECT: &'static [u8; 7] = &[b'C', b'O', b'N', b'N', b'E', b'C', b'T'];

pub const M_OPTIONS: &'static [u8; 7] = &[b'O', b'P', b'T', b'I', b'O', b'N', b'S'];

pub const M_TRACE: &'static [u8; 5] = &[b'T', b'R', b'A', b'C', b'E'];

pub const ALLOW_NAME: &'static [u8; 5] = &[b'a', b'l', b'l', b'o', b'w'];

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.1.1
//# In any production that uses the list construct, a sender MUST NOT generate empty list elements.
/// The methods `served_method` holds of (RFC 9110 §10.2.1: `Allow = #method`).
pub const ALLOW_VALUE: &'static [u8; 9] = &[b'G', b'E', b'T', b',', b' ', b'H', b'E', b'A', b'D'];

pub const IF_MATCH: &'static [u8; 8] = &[b'i', b'f', b'-', b'm', b'a', b't', b'c', b'h'];

pub const IF_NONE_MATCH: &'static [u8; 13] = &[b'i', b'f', b'-', b'n', b'o', b'n', b'e', b'-', b'm', b'a', b't', b'c', b'h'];

pub const STAR: &'static [u8; 1] = &[b'*'];

pub open spec fn served_method(m: Seq<u8>) -> bool {
    m == M_GET@ || m == M_HEAD@
}

/// The methods are h3's, letter for letter.
pub proof fn lemma_methods()
    ensures
        M_HEAD@ == lit_head_method(),
        M_CONNECT@ == lit_connect(),
        M_GET@ != M_HEAD@,
{
    assert(M_HEAD@ =~= lit_head_method());
    assert(M_CONNECT@ =~= lit_connect());
}

/// The methods RFC 9110 §9.3 defines (method names are case-sensitive, §9.1).
pub open spec fn rfc_method_known(m: Seq<u8>) -> bool {
    served_method(m) || m == M_POST@ || m == M_PUT@ || m == M_DELETE@ || m == M_CONNECT@ || m == M_OPTIONS@ || m == M_TRACE@
}

/// The values of the field lines named `n`, in order; joined by commas they are the field's value (RFC 9110 §5.3).
pub open spec fn field_values(h: Seq<(Seq<u8>, Seq<u8>)>, n: Seq<u8>) -> Seq<Seq<u8>>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        let v = field_values(h.drop_last(), n);
        if h.last().0 == n {
            v.push(h.last().1)
        } else {
            v
        }
    }
}

/// The field's value is `*`: one line, and that its value.
pub open spec fn is_star(v: Seq<Seq<u8>>) -> bool {
    v.len() == 1 && v[0] == STAR@
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.2
//# A recipient cache or origin server MUST evaluate the request
//# preconditions defined by this specification in the following order:
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.1
//# When an origin server receives a request that selects a representation
//# and that request includes an If-Match header field, the origin server
//# MUST evaluate the If-Match condition per Section 13.2 prior to
//# performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.1
//# An origin server MUST use the strong comparison function when
//# comparing entity tags for If-Match (Section 8.8.3.2), since the
//# client intends this precondition to prevent the method from being
//# applied if there have been any changes to the representation data.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.2
//# When an origin server receives a request that selects a representation
//# and that request includes an If-None-Match header field, the origin
//# server MUST evaluate the If-None-Match condition per Section 13.2
//# prior to performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.2
//# A recipient MUST use the weak comparison function when comparing
//# entity tags for If-None-Match (Section 8.8.3.2), since weak entity
//# tags can be used for cache validation even if there have been changes
//# to the representation data.
/// The status a GET or HEAD of a representation that exists and has neither an entity tag nor a modification date
/// gets from its preconditions (RFC 9110 §13.2.2). Step 1: If-Match is true for `*` alone, for no listed tag matches
/// by any comparison, and a false one is a 412. Steps 2, 4 and 5 (the date conditions, If-Range) are ignored for want
/// of a date and of Range support. Step 3: If-None-Match is false for `*` alone, which is a 304 for GET and HEAD.
pub open spec fn rfc_precondition(h: Seq<(Seq<u8>, Seq<u8>)>) -> u16 {
    let im = field_values(h, IF_MATCH@);
    let inm = field_values(h, IF_NONE_MATCH@);
    if im.len() > 0 && !is_star(im) {
        412
    } else if is_star(inm) {
        304
    } else {
        200
    }
}

/// `StaticHandler`'s status: 501 for a method RFC 9110 §9.3 does not define, 405 for one it defines and the
/// representation does not support (both before any precondition, §13.2.1), else the preconditions'.
pub open spec fn static_status(q: SpecRequest) -> u16 {
    if !rfc_method_known(q.method) {
        501
    } else if !served_method(q.method) {
        405
    } else {
        rfc_precondition(q.headers)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-15.4.5
//# The server generating a 304 response MUST generate any of the following header fields that would have been
//# sent in a 200 (OK) response to the same request:
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
//# A server MAY send a Content-Length header field in a 304 (Not Modified) response to a conditional GET
//# request (Section 15.4.5); a server MUST NOT send Content-Length in such a response unless its field value
//# equals the decimal number of octets that would have been sent in the content of a 200 (OK) response to the
//# same request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.2.1
//# An origin server MUST generate an Allow header field in a 405 (Method Not Allowed) response and MAY do so in
//# any other response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.6
//# The origin server MUST generate an Allow header field in a 405 response containing a list of the target
//# resource's currently supported methods.
/// `StaticHandler`'s response: a 200 describes its content, a 405 lists the methods, the others carry the status alone
/// (a 304 would carry of the 200's fields only those of RFC 9110 §15.4.5, and the 200 has none of them).
pub open spec fn static_response(q: SpecRequest) -> SpecResponse {
    let status = static_status(q);
    SpecResponse {
        status,
        headers: if status == 200 {
            seq![(CT_NAME@, CT_VALUE@)]
        } else if status == 405 {
            seq![(ALLOW_NAME@, ALLOW_VALUE@)]
        } else {
            Seq::empty()
        },
        // ruling REJ-R1: a HEAD response has GET's status and headers and no content (RFC 9110 §9.3.2).
        body: if status == 200 && q.method != lit_head_method() {
            RESPONSE_BODY@
        } else {
            Seq::empty()
        },
    }
}

/// Line `l`'s name is `lit`, at most a unit per byte of `lit` and one.
fn name_is(sec: &Section, l: usize, lit: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        sec.wf(),
        l < sec@.len(),
        old(b).n() > lit@.len(),
    ensures
        r == (sec@[l as int].0 == lit@),
        old(b).n() - final(b).n() <= lit@.len() + 1,
        final(b).asked() <= old(b).asked(),
{
    tick(Tracked(b), 1);
    let ghost n = sec@[l as int].0;
    if sec.name_len(l) != lit.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < lit.len()
        invariant
            b.asked() <= old(b).asked(),
            sec.wf(),
            l < sec@.len(),
            n == sec@[l as int].0,
            n.len() == lit@.len(),
            j <= lit@.len(),
            forall|k: int| 0 <= k < j ==> n[k] == lit@[k],
            b.n() >= lit@.len() - j,
            old(b).n() - b.n() <= j + 1,
        decreases lit@.len() - j,
    {
        tick(Tracked(b), 1);
        let p = sec.name_piece(l, j);
        assert(p@[0] == n[j as int]);
        if p[0] != lit[j] {
            return false;
        }
        j += 1;
    }
    assert(n =~= lit@);
    true
}

/// Line `l`'s value is `lit`, at most a unit per byte of `lit` and one.
fn value_is(sec: &Section, l: usize, lit: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        sec.wf(),
        l < sec@.len(),
        old(b).n() > lit@.len(),
    ensures
        r == (sec@[l as int].1 == lit@),
        old(b).n() - final(b).n() <= lit@.len() + 1,
        final(b).asked() <= old(b).asked(),
{
    tick(Tracked(b), 1);
    let ghost v = sec@[l as int].1;
    if sec.value_len(l) != lit.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < lit.len()
        invariant
            b.asked() <= old(b).asked(),
            sec.wf(),
            l < sec@.len(),
            v == sec@[l as int].1,
            v.len() == lit@.len(),
            j <= lit@.len(),
            forall|k: int| 0 <= k < j ==> v[k] == lit@[k],
            b.n() >= lit@.len() - j,
            old(b).n() - b.n() <= j + 1,
        decreases lit@.len() - j,
    {
        tick(Tracked(b), 1);
        if sec.value_byte(l, j) != lit[j] {
            return false;
        }
        j += 1;
    }
    assert(v =~= lit@);
    true
}

/// `rfc_method_known`.
fn method_known(req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        req.wf(),
        old(b).n() >= 64,
    ensures
        r == rfc_method_known(req@.method),
        old(b).n() - final(b).n() <= 64,
        final(b).asked() <= old(b).asked(),
{
    let s = req.section();
    let l = req.method_line();
    value_is(s, l, M_GET.as_slice(), Tracked(b)) || value_is(s, l, M_HEAD.as_slice(), Tracked(b))
        || value_is(s, l, M_POST.as_slice(), Tracked(b)) || value_is(s, l, M_PUT.as_slice(), Tracked(b))
        || value_is(s, l, M_DELETE.as_slice(), Tracked(b)) || value_is(s, l, M_CONNECT.as_slice(), Tracked(b))
        || value_is(s, l, M_OPTIONS.as_slice(), Tracked(b)) || value_is(s, l, M_TRACE.as_slice(), Tracked(b))
}

/// `served_method`.
fn method_served(req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        req.wf(),
        old(b).n() >= 16,
    ensures
        r == served_method(req@.method),
        old(b).n() - final(b).n() <= 16,
        final(b).asked() <= old(b).asked(),
{
    let s = req.section();
    let l = req.method_line();
    value_is(s, l, M_GET.as_slice(), Tracked(b)) || value_is(s, l, M_HEAD.as_slice(), Tracked(b))
}

/// A name on two lines counts twice.
proof fn lemma_one_line(f: Seq<(Seq<u8>, Seq<u8>)>, n: Seq<u8>, i: int)
    requires
        0 <= i < f.len(),
        f[i].0 == n,
    ensures
        count_name(f, n) >= 1,
        count_name(f, n) <= 1 ==> lookup(f, n) == Some(f[i].1),
    decreases f.len(),
{
    h3::req_fold::lemma_find(f, n);
    let p = f.drop_last();
    if i < p.len() {
        assert(p[i] == f[i]);
        lemma_one_line(p, n, i);
    }
    let k = find_name(f, n)->Some_0;
    if k != i && count_name(f, n) <= 1 {
        if k < p.len() {
            assert(p[k] == f[k]);
            lemma_one_line(p, n, k);
        }
    }
}

proof fn lemma_headers_len(f: Seq<(Seq<u8>, Seq<u8>)>)
    ensures
        request_headers(f).len() <= f.len(),
    decreases f.len(),
{
    if f.len() > 0 {
        lemma_headers_len(f.drop_last());
    }
}

/// A request other than CONNECT has at most `MAX_LINES` headers. `l` is its method's line.
proof fn lemma_header_count(req: &SecRequest, l: int)
    requires
        req.wf(),
        served_method(req@.method),
        0 <= l < req.lines().len() <= MAX_LINES,
        req.lines()[l].0 == lit_method(),
        req.lines()[l].1 == req@.method,
    ensures
        req@.headers.len() <= MAX_LINES,
{
    let f = req.lines();
    req.lemma_wf();
    lemma_one_line(f, lit_method(), l);
    assert(req@.method != lit_connect()) by {
        assert(M_GET@.len() != lit_connect().len() && M_HEAD@.len() != lit_connect().len());
    }
    assert(req.head() == SpecRequestHead::Request(req@));
    lemma_headers_len(f);
}

/// What `precondition` keeps of the lines named `n` read so far: how many, and whether they are `*` alone.
pub open spec fn seen_ok(v: Seq<Seq<u8>>, any: bool, star: bool) -> bool {
    any == (v.len() > 0) && star == is_star(v)
}

/// `rfc_precondition` in one pass over the header lines, at most 25 units each.
fn precondition(req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: u16)
    requires
        req.wf(),
        served_method(req@.method),
        old(b).n() >= 25 * MAX_LINES,
    ensures
        r == rfc_precondition(req@.headers),
        old(b).n() - final(b).n() <= 25 * MAX_LINES,
        final(b).asked() <= old(b).asked(),
{
    let s = req.section();
    let l = req.method_line();
    let n = req.header_count();
    let ghost h = req@.headers;
    proof {
        s.lemma_wf();
        lemma_header_count(req, l as int);
    }
    let (mut im, mut im_star, mut inm, mut inm_star) = (false, false, false, false);
    let mut i: usize = 0;
    proof {
        assert(h.take(0) =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    }
    while i < n
        invariant
            b.asked() <= old(b).asked(),
            req.wf(),
            s.wf(),
            s@ == req.lines(),
            h == req@.headers,
            n == h.len(),
            n <= MAX_LINES,
            i <= n,
            seen_ok(field_values(h.take(i as int), IF_MATCH@), im, im_star),
            seen_ok(field_values(h.take(i as int), IF_NONE_MATCH@), inm, inm_star),
            b.n() >= 25 * (MAX_LINES - i),
            old(b).n() - b.n() <= 25 * i,
        decreases n - i,
    {
        let l = req.header_line(i);
        proof {
            assert(h.take(i + 1).drop_last() =~= h.take(i as int));
            assert(h.take(i + 1).last() == h[i as int]);
            assert(IF_MATCH@.len() != lit_cookie().len() && IF_NONE_MATCH@.len() != lit_cookie().len());
            assert(IF_MATCH@.len() != IF_NONE_MATCH@.len());
        }
        if name_is(s, l, IF_MATCH.as_slice(), Tracked(b)) {
            im_star = !im && value_is(s, l, STAR.as_slice(), Tracked(b));
            im = true;
        } else if name_is(s, l, IF_NONE_MATCH.as_slice(), Tracked(b)) {
            inm_star = !inm && value_is(s, l, STAR.as_slice(), Tracked(b));
            inm = true;
        }
        i += 1;
    }
    proof {
        assert(h.take(n as int) =~= h);
    }
    if im && !im_star {
        412
    } else if inm_star {
        304
    } else {
        200
    }
}

/// `status` with one header line and the body, at most `RESP_MAX`.
fn reply(status: u16, name: &[u8], value: &[u8], body: Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
    requires
        name@.len() + value@.len() + body@.len() <= 128,
    ensures
        r@ == (SpecResponse { status, headers: seq![(name@, value@)], body: body@ }),
        resp_size(r) <= RESP_MAX,
        final(b).n() == old(b).n(),
        sized() ==> final(b).asked() <= old(b).asked() + 0x100,
{
    // one line, made with its room: a push into an empty list asks for more than a line
    let mut headers = Vec::with_capacity(1);
    proof {
        if sized() {
            lemma_line_size();
        }
        b.ask(slot_bytes::<FieldLine>());
    }
    let name = byteq::room::copy_in(name, Tracked(Budget::room(b, name@.len())));
    let value = byteq::room::copy_in(value, Tracked(Budget::room(b, value@.len())));
    headers.push(FieldLine { name, value });
    let r = Response { status, headers, body };
    proof {
        assert(r@.headers =~= seq![(name@, value@)]);
        let f = resp_fields(r@);
        assert(f.len() == 2);
        assert(f.drop_last().drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
        reveal_with_fuel(fields_size, 3);
    }
    r
}

/// `status` alone.
fn reply_bare(status: u16) -> (r: Response)
    ensures
        r@ == (SpecResponse { status, headers: Seq::empty(), body: Seq::empty() }),
        resp_size(r) <= RESP_MAX,
{
    let r = Response { status, headers: Vec::new(), body: Vec::new() };
    proof {
        assert(r@.headers =~= Seq::empty());
        assert(r@.body =~= Seq::empty());
        let f = resp_fields(r@);
        assert(f.len() == 1);
        assert(f.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
        reveal_with_fuel(fields_size, 2);
    }
    r
}

/// The verified default handler (§9.2): one fixed representation, whatever the target, for GET and HEAD.
pub struct StaticHandler;

impl Handler for StaticHandler {
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore If-Modified-Since if the request contains an If-None-Match header field; the
    //# condition in If-None-Match is considered to be a more accurate replacement for the condition in If-
    //# Modified-Since, and the two are only combined for the sake of interoperating with older
    //# intermediaries that might not implement If-None-Match.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore the If-Modified-Since header field if the received field value is not a
    //# valid HTTP-date, the field value has more than one member, or if the request method is neither GET
    //# nor HEAD.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore the If-Modified-Since header field if the resource does not have a
    //# modification date available.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore If-Unmodified-Since if the request contains an If-Match header field; the
    //# condition in If-Match is considered to be a more accurate replacement for the condition in
    //# If-Unmodified- Since, and the two are only combined for the sake of interoperating with older
    //# intermediaries that might not implement If-Match.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore the If-Unmodified-Since header field if the received field value is not a
    //# valid HTTP-date (including when the field value appears to be a list of dates).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore the If-Unmodified-Since header field if the resource does not have a
    //# modification date available.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# A server MUST ignore an If- Range header field received in a request that does not contain a Range
    //# header field.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# An origin server MUST ignore an If-Range header field received in a request for a target resource
    //# that does not support Range requests.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# A recipient of an If-Range header field MUST ignore the Range header field if the If-Range condition
    //# evaluates to false.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.1
    //# Likewise, a server MUST ignore the conditional request header fields defined by this specification
    //# when received with a request method that does not involve the selection or modification of a
    //# selected representation, such as CONNECT, OPTIONS, or TRACE.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.2
    //# A server MUST ignore a Range header field received with a request method that is unrecognized or for
    //# which range handling is not defined.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.2
    //# An origin server MUST ignore a Range header field that contains a range unit it does not understand.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.4
    //# A server MUST ignore a Content-Range header field received in a request with a method for which
    //# Content-Range support is not defined.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.7
    //# An origin server that receives a Content-Location field in a request message MUST treat the
    //# information as transitory request context rather than as metadata to be saved verbatim as part of
    //# the representation.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.7
    //# However, an origin server MUST NOT use such context information to alter the request semantics.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-3.3
    //# As a result, a server MUST NOT assume that two requests on the same connection are from the same
    //# user agent unless the connection is secured and specific to that agent.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-2.2
    //# A sender MUST NOT generate protocol elements that do not match the grammar defined by the
    //# corresponding ABNF rules.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-2.2
    //# Within a given message, a sender MUST NOT generate protocol elements or syntax alternatives that are
    //# only allowed to be generated by participants in other roles (i.e., a role that the sender does not
    //# have for that message).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-5.3
    //# This means that, aside from the well-known exception noted below, a sender MUST NOT generate
    //# multiple field lines with the same name in a message (whether in the headers or trailers) or append
    //# a field line when a field line of the same name already exists in the message, unless that field's
    //# definition allows multiple field line values to be recombined as a comma-separated list (i.e., at
    //# least one alternative of the field's definition allows a comma-separated list, such as an ABNF rule
    //# of #(values) defined in Section 5.6.1).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-6.6.1
    //# An origin server without a clock MUST NOT generate a Date header field.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.8.2.1
    //# An origin server without a clock MUST NOT generate a Last-Modified date for a response unless that
    //# date value was assigned to the resource by some other system (presumably one with a clock).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.4
    //# An origin server MUST NOT send a validator field (Section 8.8), such as an ETag or Last-Modified
    //# field, in a successful response to PUT unless the request's representation data was saved without
    //# any transformation applied to the content (i.e., the resource's new representation data is identical
    //# to the content received in the PUT request) and the validator field value reflects the new
    //# representation.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
    //# A server MAY send a Content-Length header field in a response to a HEAD request (Section 9.3.2); a
    //# server MUST NOT send Content-Length in such a response unless its field value equals the decimal
    //# number of octets that would have been sent in the content of a response if the same request had used
    //# the GET method.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
    //# All general-purpose servers MUST support the methods GET and HEAD.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.2
    //# The HEAD method is identical to GET except that the server MUST NOT send content in the response.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-2.4
    //# A recipient MUST interpret a received protocol element according to
    //# the semantics defined for it by this specification, including
    //# extensions to this specification, unless the recipient has determined
    //# (through experience or configuration) that the sender incorrectly
    //# implements what is implied by those semantics.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.1
    //# Except when excluded below, a recipient cache or origin server MUST
    //# evaluate received request preconditions after it has successfully
    //# performed its normal request checks and just before it would process
    //# the request content (if any) or perform the action associated with the
    //# request method.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.1
    //# An origin server that evaluates an If-Match condition MUST NOT perform
    //# the requested method if the condition evaluates to false.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.2
    //# An origin server that evaluates an If-None-Match condition MUST NOT
    //# perform the requested method if the condition evaluates to false;
    //# instead, the origin server MUST respond with either a) the 304 (Not
    //# Modified) status code if the request method is GET or HEAD or b) the
    //# 412 (Precondition Failed) status code for all other request methods.
    /// The response is a function of the method, If-Match and If-None-Match alone (`static_response`), so every field
    /// the rules above have a server ignore is ignored.
    fn respond(&mut self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        ensures
            r@ == static_response(req@),
    {
        if !method_known(req, Tracked(b)) {
            return reply_bare(501);
        }
        if !method_served(req, Tracked(b)) {
            return reply(405, ALLOW_NAME.as_slice(), ALLOW_VALUE.as_slice(), Vec::new(), Tracked(b));
        }
        let status = precondition(req, Tracked(b));
        if status != 200 {
            return reply_bare(status);
        }
        let body = if req.is_head_method() { Vec::new() } else { byteq::room::copy_in(RESPONSE_BODY.as_slice(), Tracked(Budget::room(b, RESPONSE_BODY@.len()))) };
        reply(200, CT_NAME.as_slice(), CT_VALUE.as_slice(), body, Tracked(b))
    }
}

/// What judging a request's authority may tick: its copy, and the lookup (`C_COVERS`).
pub open spec fn c_authority() -> nat {
    0x8000
}

/// The response to `q` of a server whose certificate names `names`: 421 (RFC 9110 §15.5.20) for an authority they do not
/// cover, else the handler's.
pub open spec fn spec_answer(names: Seq<Seq<u8>>, q: SpecRequest) -> SpecResponse {
    if covers(names, q.authority) {
        static_response(q)
    } else {
        SpecResponse { status: 421, headers: Seq::empty(), body: Seq::empty() }
    }
}

/// `names` cover `req`'s authority.
fn authority_covered(names: &Names, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        names.wf(),
        req.wf(),
        old(b).n() >= c_authority(),
    ensures
        r == covers(names@, req@.authority),
        old(b).n() - final(b).n() <= c_authority(),
        final(b).asked() <= old(b).asked() + 0x800,
{
    let l = match req.authority_line() {
        Some(l) => l,
        None => {
            proof {
                lemma_covers_len(names@, req@.authority);
            }
            return false;
        },
    };
    let s = req.section();
    proof {
        s.lemma_wf();
    }
    let n = s.value_len(l);
    if n > MAX_AUTHORITY {
        proof {
            lemma_covers_len(names@, req@.authority);
        }
        return false;
    }
    proof {
        b.ask(n as nat);
    }
    let mut a: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            b.asked() <= old(b).asked() + n,
            req.wf(),
            s.wf(),
            s@ == req.lines(),
            l < s@.len(),
            s@[l as int].1 == req@.authority,
            n == req@.authority.len(),
            n <= MAX_AUTHORITY,
            i <= n,
            a@ == req@.authority.take(i as int),
            b.n() >= c_authority() - i,
            old(b).n() - b.n() <= i,
        decreases n - i,
    {
        tick(Tracked(b), 1);
        a.push(s.value_byte(l, i));
        proof {
            assert(a@ =~= req@.authority.take(i + 1));
        }
        i += 1;
    }
    proof {
        assert(a@ =~= req@.authority);
    }
    names.covers(a.as_slice(), Tracked(b))
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-7.4
//# In particular, a request for an "https" resource MUST be rejected
//# unless it has been received over a connection that has been secured
//# via a certificate valid for that target URI's origin, as defined by
//# Section 4.2.2.
/// The answer to `req`: the authority is judged before the handler sees the request.
pub fn answer(handler: &mut StaticHandler, names: &Names, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
    requires
        names.wf(),
        req.wf(),
        old(b).n() >= c_authority() + c_resp(),
    ensures
        r@ == spec_answer(names@, req@),
        old(b).n() - final(b).n() <= c_authority() + c_resp(),
        resp_size(r) <= RESP_MAX,
        sized() ==> final(b).asked() <= old(b).asked() + m_answer(),
{
    if authority_covered(names, req, Tracked(b)) {
        handler.respond(req, Tracked(b))
    } else {
        reply_bare(421)
    }
}

/// `Handler` is satisfiable (§7.3): from every budget its requires admits, a result spending nothing meets its
/// ensures, whatever the response.
#[allow(non_snake_case)]
pub proof fn sat_Handler(n0: nat) -> (n1: nat)
    requires
        n0 >= c_resp(),
    ensures
        n0 - n1 <= c_resp(),
{
    n0
}

} // verus!
