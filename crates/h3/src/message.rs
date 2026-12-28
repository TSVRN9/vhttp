//! HTTP message validation for HTTP/3 (RFC 9114 §4.2-§4.4, §10.3) over decoded QPACK field lines:
//! request and trailer validation proved equal to RFC-transcribed specs, cookie merging, and a
//! response check that establishes `encode_field_section`'s preconditions. RFC 9110 field syntax
//! (§5.1 field-name = token, §5.5 field-content) is cited in plain comments: RFC 9110 is not in the
//! Duvet config.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use crate::codes::H3_MESSAGE_ERROR;
// Read only by `validate_request`'s requires, erased by a plain `cargo build`.
#[allow(unused_imports)]
use crate::limits::MAX_FIELD_SECTION_SIZE;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
// `fields_view` is ghost, erased by a plain `cargo build`.
#[allow(unused_imports)]
use crate::qpack::field_section::*;
use crate::qpack::int::PREFIX_INT_MAX;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::req_spec::allowed_hdr_err;
#[allow(unused_imports)]
use crate::request::{Phase, ReqError};
use crate::uri::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

pub struct Request {
    pub method: Vec<u8>,
    pub scheme: Vec<u8>,
    pub authority: Vec<u8>,
    pub path: Vec<u8>,
    /// Regular fields in received order, with cookie lines merged.
    pub headers: Vec<FieldLine>,
}

pub enum RequestHead {
    Request(Request),
    /// A well-formed CONNECT, surfaced so the connection can answer 501.
    Connect { authority: Vec<u8> },
}

pub struct Response {
    pub status: u16,
    pub headers: Vec<FieldLine>,
    pub body: Vec<u8>,
}

pub struct SpecRequest {
    pub method: Seq<u8>,
    pub scheme: Seq<u8>,
    pub authority: Seq<u8>,
    pub path: Seq<u8>,
    pub headers: Fields,
}

pub enum SpecRequestHead {
    Request(SpecRequest),
    Connect { authority: Seq<u8> },
}

pub struct SpecResponse {
    pub status: u16,
    pub headers: Fields,
    pub body: Seq<u8>,
}

impl View for Request {
    type V = SpecRequest;

    open spec fn view(&self) -> SpecRequest {
        SpecRequest {
            method: self.method@,
            scheme: self.scheme@,
            authority: self.authority@,
            path: self.path@,
            headers: fields_view(self.headers@),
        }
    }
}

impl View for RequestHead {
    type V = SpecRequestHead;

    open spec fn view(&self) -> SpecRequestHead {
        match self {
            RequestHead::Request(r) => SpecRequestHead::Request(r@),
            RequestHead::Connect { authority } => SpecRequestHead::Connect {
                authority: authority@,
            },
        }
    }
}

impl View for Response {
    type V = SpecResponse;

    open spec fn view(&self) -> SpecResponse {
        SpecResponse {
            status: self.status,
            headers: fields_view(self.headers@),
            body: self.body@,
        }
    }
}

// Byte-string literals: a spec constant and an exec twin proved equal to it.
pub open spec fn lit_method() -> Seq<u8> {
    seq![58u8, 109u8, 101u8, 116u8, 104u8, 111u8, 100u8]
}

pub(crate) fn x_method() -> (r: [u8; 7])
    ensures
        r@ == lit_method(),
{
    let l = [58u8, 109u8, 101u8, 116u8, 104u8, 111u8, 100u8];
    assert(l@ =~= lit_method());
    l
}

pub open spec fn lit_scheme() -> Seq<u8> {
    seq![58u8, 115u8, 99u8, 104u8, 101u8, 109u8, 101u8]
}

pub(crate) fn x_scheme() -> (r: [u8; 7])
    ensures
        r@ == lit_scheme(),
{
    let l = [58u8, 115u8, 99u8, 104u8, 101u8, 109u8, 101u8];
    assert(l@ =~= lit_scheme());
    l
}

pub open spec fn lit_authority() -> Seq<u8> {
    seq![58u8, 97u8, 117u8, 116u8, 104u8, 111u8, 114u8, 105u8, 116u8, 121u8]
}

pub(crate) fn x_authority() -> (r: [u8; 10])
    ensures
        r@ == lit_authority(),
{
    let l = [58u8, 97u8, 117u8, 116u8, 104u8, 111u8, 114u8, 105u8, 116u8, 121u8];
    assert(l@ =~= lit_authority());
    l
}

pub open spec fn lit_path() -> Seq<u8> {
    seq![58u8, 112u8, 97u8, 116u8, 104u8]
}

pub(crate) fn x_path() -> (r: [u8; 5])
    ensures
        r@ == lit_path(),
{
    let l = [58u8, 112u8, 97u8, 116u8, 104u8];
    assert(l@ =~= lit_path());
    l
}

pub open spec fn lit_connection() -> Seq<u8> {
    seq![99u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8]
}

pub(crate) fn x_connection() -> (r: [u8; 10])
    ensures
        r@ == lit_connection(),
{
    let l = [99u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8];
    assert(l@ =~= lit_connection());
    l
}

pub open spec fn lit_keep_alive() -> Seq<u8> {
    seq![107u8, 101u8, 101u8, 112u8, 45u8, 97u8, 108u8, 105u8, 118u8, 101u8]
}

pub(crate) fn x_keep_alive() -> (r: [u8; 10])
    ensures
        r@ == lit_keep_alive(),
{
    let l = [107u8, 101u8, 101u8, 112u8, 45u8, 97u8, 108u8, 105u8, 118u8, 101u8];
    assert(l@ =~= lit_keep_alive());
    l
}

pub open spec fn lit_proxy_connection() -> Seq<u8> {
    seq![112u8, 114u8, 111u8, 120u8, 121u8, 45u8, 99u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8]
}

pub(crate) fn x_proxy_connection() -> (r: [u8; 16])
    ensures
        r@ == lit_proxy_connection(),
{
    let l = [112u8, 114u8, 111u8, 120u8, 121u8, 45u8, 99u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8];
    assert(l@ =~= lit_proxy_connection());
    l
}

pub open spec fn lit_transfer_encoding() -> Seq<u8> {
    seq![116u8, 114u8, 97u8, 110u8, 115u8, 102u8, 101u8, 114u8, 45u8, 101u8, 110u8, 99u8, 111u8, 100u8, 105u8, 110u8, 103u8]
}

pub(crate) fn x_transfer_encoding() -> (r: [u8; 17])
    ensures
        r@ == lit_transfer_encoding(),
{
    let l = [116u8, 114u8, 97u8, 110u8, 115u8, 102u8, 101u8, 114u8, 45u8, 101u8, 110u8, 99u8, 111u8, 100u8, 105u8, 110u8, 103u8];
    assert(l@ =~= lit_transfer_encoding());
    l
}

pub open spec fn lit_upgrade() -> Seq<u8> {
    seq![117u8, 112u8, 103u8, 114u8, 97u8, 100u8, 101u8]
}

pub(crate) fn x_upgrade() -> (r: [u8; 7])
    ensures
        r@ == lit_upgrade(),
{
    let l = [117u8, 112u8, 103u8, 114u8, 97u8, 100u8, 101u8];
    assert(l@ =~= lit_upgrade());
    l
}

pub open spec fn lit_te() -> Seq<u8> {
    seq![116u8, 101u8]
}

pub(crate) fn x_te() -> (r: [u8; 2])
    ensures
        r@ == lit_te(),
{
    let l = [116u8, 101u8];
    assert(l@ =~= lit_te());
    l
}

pub open spec fn lit_trailers() -> Seq<u8> {
    seq![116u8, 114u8, 97u8, 105u8, 108u8, 101u8, 114u8, 115u8]
}

pub(crate) fn x_trailers() -> (r: [u8; 8])
    ensures
        r@ == lit_trailers(),
{
    let l = [116u8, 114u8, 97u8, 105u8, 108u8, 101u8, 114u8, 115u8];
    assert(l@ =~= lit_trailers());
    l
}

pub open spec fn lit_cookie() -> Seq<u8> {
    seq![99u8, 111u8, 111u8, 107u8, 105u8, 101u8]
}

pub(crate) fn x_cookie() -> (r: [u8; 6])
    ensures
        r@ == lit_cookie(),
{
    let l = [99u8, 111u8, 111u8, 107u8, 105u8, 101u8];
    assert(l@ =~= lit_cookie());
    l
}

pub open spec fn lit_host() -> Seq<u8> {
    seq![104u8, 111u8, 115u8, 116u8]
}

pub(crate) fn x_host() -> (r: [u8; 4])
    ensures
        r@ == lit_host(),
{
    let l = [104u8, 111u8, 115u8, 116u8];
    assert(l@ =~= lit_host());
    l
}

pub open spec fn lit_content_length() -> Seq<u8> {
    seq![99u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 108u8, 101u8, 110u8, 103u8, 116u8, 104u8]
}

pub(crate) fn x_content_length() -> (r: [u8; 14])
    ensures
        r@ == lit_content_length(),
{
    let l = [99u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 108u8, 101u8, 110u8, 103u8, 116u8, 104u8];
    assert(l@ =~= lit_content_length());
    l
}

/// "OPTIONS"
pub open spec fn lit_options() -> Seq<u8> {
    seq![79u8, 80u8, 84u8, 73u8, 79u8, 78u8, 83u8]  // rfc-quantity: seq!: the method name "OPTIONS" (RFC 9110 §9.3.7)
}

pub(crate) fn x_options() -> (r: [u8; 7])
    ensures
        r@ == lit_options(),
{
    let l = [79u8, 80u8, 84u8, 73u8, 79u8, 78u8, 83u8];
    assert(l@ =~= lit_options());
    l
}

pub open spec fn lit_connect() -> Seq<u8> {
    seq![67u8, 79u8, 78u8, 78u8, 69u8, 67u8, 84u8]
}

pub(crate) fn x_connect() -> (r: [u8; 7])
    ensures
        r@ == lit_connect(),
{
    let l = [67u8, 79u8, 78u8, 78u8, 69u8, 67u8, 84u8];
    assert(l@ =~= lit_connect());
    l
}

pub open spec fn lit_http() -> Seq<u8> {
    seq![104u8, 116u8, 116u8, 112u8]
}

pub(crate) fn x_http() -> (r: [u8; 4])
    ensures
        r@ == lit_http(),
{
    let l = [104u8, 116u8, 116u8, 112u8];
    assert(l@ =~= lit_http());
    l
}

pub open spec fn lit_https() -> Seq<u8> {
    seq![104u8, 116u8, 116u8, 112u8, 115u8]
}

pub(crate) fn x_https() -> (r: [u8; 5])
    ensures
        r@ == lit_https(),
{
    let l = [104u8, 116u8, 116u8, 112u8, 115u8];
    assert(l@ =~= lit_https());
    l
}

pub open spec fn lit_semi() -> Seq<u8> {
    seq![59u8, 32u8]
}

fn x_semi() -> (r: [u8; 2])
    ensures
        r@ == lit_semi(),
{
    let l = [59u8, 32u8];
    assert(l@ =~= lit_semi());
    l
}

// =============================================================================
// Byte helpers
// =============================================================================

/// The cost constant of `eq_bytes_w`.
#[verifier::inline]
pub open spec fn c_eq() -> nat {
    1
}

/// `eq_bytes` with its cost: one unit for the length check, one per byte compared.
pub fn eq_bytes_w(a: &[u8], b: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (a@ == b@),
        r.1@ <= c_eq() * ((if a@.len() <= b@.len() {
            a@.len()
        } else {
            b@.len()
        }) + 1),
{
    let ghost mut work: nat = 1;
    if a.len() != b.len() {
        return (false, Ghost(work));
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
            work == i + 1,
        decreases a.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        if a[i] != b[i] {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    assert(a@ =~= b@);
    (true, Ghost(work))
}

pub fn eq_bytes(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    eq_bytes_w(a, b).0
}

// =============================================================================
// RFC 9110 field syntax (Global Constraints), plus RFC 9114 §4.2 / §10.3 on the failure case
// =============================================================================

/// RFC 9110 §5.6.2 `tchar`, minus uppercase ALPHA: a byte allowed in a lowercase field name.
pub open spec fn tchar_lc_spec(b: u8) -> bool {
    b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 || b == 42 || b == 43 || b == 45
        || b == 46 || b == 94 || b == 95 || b == 96 || b == 124 || b == 126 || (48 <= b && b <= 57)
        || (97 <= b && b <= 122)
}

pub fn tchar_lc(b: u8) -> (r: bool)
    ensures
        r == tchar_lc_spec(b),
{
    b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 || b == 42 || b == 43 || b == 45
        || b == 46 || b == 94 || b == 95 || b == 96 || b == 124 || b == 126 || (48 <= b && b <= 57)
        || (97 <= b && b <= 122)
}

/// RFC 9110 §5.6.2 `tchar`: "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~" /
/// DIGIT / ALPHA.
pub open spec fn tchar_spec(b: u8) -> bool {
    b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 || b == 42 || b == 43 || b == 45  // rfc-quantity: b: a character of a method, matched against tchar (RFC 9110 §5.6.2)
        || b == 46 || b == 94 || b == 95 || b == 96 || b == 124 || b == 126 || (48 <= b && b <= 57)  // rfc-quantity: b: a character of a method, matched against tchar (RFC 9110 §5.6.2)
        || (97 <= b && b <= 122) || (65 <= b && b <= 90)  // rfc-quantity: b: a character of a method, matched against tchar (RFC 9110 §5.6.2)
}

pub fn tchar(b: u8) -> (r: bool)
    ensures
        r == tchar_spec(b),
{
    tchar_lc(b) || (65 <= b && b <= 90)
}

/// RFC 9110 §5.6.2: `token = 1*tchar`. A method is one (§9.1: `method = token`).
pub open spec fn rfc_token(v: Seq<u8>) -> bool
    decreases v.len(),
{
    v.len() > 0 && tchar_spec(v.last()) && (v.len() == 1 || rfc_token(v.drop_last()))  // rfc-quantity: v: the :method pseudo-header field's value, a token (RFC 9114 §4.3.1, RFC 9110 §9.1, §5.6.2)
}

/// `rfc_token` by index.
pub proof fn lemma_token(v: Seq<u8>)
    ensures
        rfc_token(v) == (v.len() > 0 && forall|i: int| 0 <= i < v.len() ==> tchar_spec(#[trigger] v[i])),
    decreases v.len(),
{
    if v.len() > 1 {
        let p = v.drop_last();
        lemma_token(p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == v[i] by {}
        if rfc_token(v) {
            assert forall|i: int| 0 <= i < v.len() implies tchar_spec(#[trigger] v[i]) by {
                if i < p.len() {
                    assert(p[i] == v[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < v.len() ==> tchar_spec(#[trigger] v[i]) {
            assert(tchar_spec(v[v.len() - 1]));
            assert forall|i: int| 0 <= i < p.len() implies tchar_spec(#[trigger] p[i]) by {
                assert(v[i] == p[i]);
            }
        }
    }
}

/// RFC 9110 §5.5 `field-vchar`: VCHAR (0x21-0x7e) or obs-text (0x80-0xff).
pub open spec fn vchar_spec(b: u8) -> bool {
    (0x21 <= b && b <= 0x7e) || b >= 0x80
}

pub fn vchar(b: u8) -> (r: bool)
    ensures
        r == vchar_spec(b),
{
    (0x21 <= b && b <= 0x7e) || b >= 0x80
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
//# A request or
//# response containing uppercase characters in field names MUST be
//# treated as malformed.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.3
//# Requests or responses containing invalid field names MUST be treated
//# as malformed.
/// RFC 9110 §5.1: a non-empty run of lowercase `tchar`s.
pub open spec fn valid_field_name(n: Seq<u8>) -> bool {
    n.len() > 0 && forall|i: int| 0 <= i < n.len() ==> tchar_lc_spec(#[trigger] n[i])
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-10.3
//# Any request or response that contains a
//# character not permitted in a field value MUST be treated as
//# malformed.
/// RFC 9110 §5.5 `field-content`: empty, or first and last bytes are `field-vchar` and every
/// interior byte is `field-vchar`, SP or HTAB.
pub open spec fn valid_field_value(v: Seq<u8>) -> bool {
    v.len() == 0 || (vchar_spec(v[0]) && vchar_spec(v[v.len() - 1]) && forall|i: int|
        0 <= i < v.len() ==> vchar_spec(#[trigger] v[i]) || v[i] == 32 || v[i] == 9)
}

/// `field_name_ok` with its cost: one unit per byte checked, and one.
pub fn field_name_ok_w(n: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == valid_field_name(n@),
        r.1@ <= n@.len() + 1,
{
    if n.len() == 0 {
        return (false, Ghost(1));
    }
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < n.len()
        invariant
            i <= n.len(),
            work == i + 1,
            forall|k: int| 0 <= k < i ==> tchar_lc_spec(#[trigger] n@[k]),
        decreases n.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        if !tchar_lc(n[i]) {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

pub fn field_name_ok(n: &[u8]) -> (r: bool)
    ensures
        r == valid_field_name(n@),
{
    field_name_ok_w(n).0
}

/// `field_value_ok` with its cost: one unit per byte checked, and one.
pub fn field_value_ok_w(v: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == valid_field_value(v@),
        r.1@ <= v@.len() + 1,
{
    if v.len() == 0 {
        return (true, Ghost(1));
    }
    if !vchar(v[0]) || !vchar(v[v.len() - 1]) {
        return (false, Ghost(1));
    }
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            work == i + 1,
            forall|k: int| 0 <= k < i ==> vchar_spec(#[trigger] v@[k]) || v@[k] == 32 || v@[k] == 9,
        decreases v.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        if !(vchar(v[i]) || v[i] == 32 || v[i] == 9) {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

pub fn field_value_ok(v: &[u8]) -> (r: bool)
    ensures
        r == valid_field_value(v@),
{
    field_value_ok_w(v).0
}

// =============================================================================
// Specs over decoded field lines (name, value)
// =============================================================================

pub open spec fn is_pseudo(n: Seq<u8>) -> bool {
    n.len() > 0 && n[0] == 58
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# The following pseudo-header fields are defined for requests:
/// The request pseudo-headers this server accepts.
pub open spec fn request_pseudo(n: Seq<u8>) -> bool {
    n == lit_method() || n == lit_scheme() || n == lit_authority() || n == lit_path()
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
//# any
//# message containing connection-specific fields MUST be treated as
//# malformed.
pub open spec fn conn_specific(n: Seq<u8>) -> bool {
    n == lit_connection() || n == lit_keep_alive() || n == lit_proxy_connection() || n
        == lit_transfer_encoding() || n == lit_upgrade()
}

/// First index whose name is `name`.
pub open spec fn find_name(s: Fields, name: Seq<u8>) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        match find_name(s.drop_last(), name) {
            Some(k) => Some(k),
            None => if s.last().0 == name {
                Some(s.len() - 1)
            } else {
                None
            },
        }
    }
}

pub(crate) proof fn lemma_find_name(s: Fields, name: Seq<u8>)
    ensures
        match find_name(s, name) {
            Some(k) => 0 <= k < s.len() && s[k].0 == name,
            None => forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).0 != name,
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find_name(s.drop_last(), name);
        assert forall|j: int| 0 <= j < s.len() - 1 implies s.drop_last()[j] == #[trigger] s[j] by {}
    }
}

/// Value of the first field named `name`.
pub open spec fn lookup(s: Fields, name: Seq<u8>) -> Option<Seq<u8>> {
    match find_name(s, name) {
        Some(k) => if 0 <= k < s.len() {
            Some(s[k].1)
        } else {
            None
        },
        None => None,
    }
}

pub open spec fn count_name(s: Fields, name: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_name(s.drop_last(), name) + if s.last().0 == name {
            1nat
        } else {
            0nat
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# Endpoints MUST treat a request or response that contains
//# undefined or invalid pseudo-header fields as malformed.
/// Every name is an accepted pseudo-header or a valid field name, and every value is valid. A
/// name starting with `:` is never a valid field name, so unknown pseudo-headers fail here.
pub open spec fn fields_syntax_ok(f: Fields) -> bool {
    forall|i: int|
        0 <= i < f.len() ==> (request_pseudo((#[trigger] f[i]).0) || valid_field_name(f[i].0))
            && valid_field_value(f[i].1)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# All pseudo-header fields MUST appear in the header section before
//# regular header fields.
pub open spec fn pseudo_first(f: Fields) -> bool {
    forall|i: int, j: int|
        0 <= i < j < f.len() && !is_pseudo((#[trigger] f[i]).0) ==> !is_pseudo(
            (#[trigger] f[j]).0,
        )
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# All HTTP/3 requests MUST include exactly one value for the :method,
//# :scheme, and :path pseudo-header fields, unless the request is a
//# CONNECT request; see Section 4.4.
/// No request pseudo-header repeats. (Presence is checked in `rfc_validate_request`.) A repeated
/// `host` is rejected too: hardening, since RFC 9110 §5.3 says Host is not a list field, so a sender
/// MUST NOT repeat it.
pub open spec fn pseudo_once(f: Fields) -> bool {
    count_name(f, lit_method()) <= 1 && count_name(f, lit_scheme()) <= 1 && count_name(
        f,
        lit_authority(),
    ) <= 1 && count_name(f, lit_path()) <= 1 && count_name(f, lit_host()) <= 1
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
//# The only exception to this is the TE header field, which MAY be
//# present in an HTTP/3 request header; when it is, it MUST NOT contain
//# any value other than "trailers".
pub open spec fn no_conn_fields(f: Fields) -> bool {
    forall|i: int|
        0 <= i < f.len() ==> !conn_specific((#[trigger] f[i]).0) && (f[i].0 == lit_te() ==> f[i].1
            == lit_trailers())
}

/// Decimal value of the digits of `s` (a non-digit counts as 0).
pub open spec fn digits_val(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let c = s.last();
        digits_val(s.drop_last()) * 10 + if 48 <= c && c <= 57 {
            (c - 48) as int
        } else {
            0int
        }
    }
}

/// RFC 9110 §8.6 `Content-Length = 1*DIGIT`, here also required to fit a `u64`.
pub open spec fn cl_valid(v: Seq<u8>) -> bool {
    v.len() > 0 && (forall|i: int| 0 <= i < v.len() ==> 48 <= #[trigger] v[i] && v[i] <= 57)
        && digits_val(v) < 0x1_0000_0000_0000_0000
}

/// Every `content-length` value is valid and equal to the first one.
pub open spec fn cl_ok(f: Fields) -> bool {
    forall|i: int|
        0 <= i < f.len() && (#[trigger] f[i]).0 == lit_content_length() ==> cl_valid(f[i].1)
            && lookup(f, lit_content_length()) == Some(f[i].1)
}

pub open spec fn common_ok(f: Fields) -> bool {
    fields_syntax_ok(f) && pseudo_first(f) && pseudo_once(f) && no_conn_fields(f) && cl_ok(f)
}

/// `Some(n)` when the first `content-length` is valid.
pub open spec fn rfc_content_length(f: Fields) -> Option<u64> {
    match lookup(f, lit_content_length()) {
        Some(v) => if cl_valid(v) {
            Some(digits_val(v) as u64)
        } else {
            None
        },
        None => None,
    }
}

/// RFC 3986 section 3.1: schemes are case-insensitive. `lit` is lowercase.
pub open spec fn eq_ci(s: Seq<u8>, lit: Seq<u8>) -> bool {
    s.len() == lit.len() && forall|i: int|
        0 <= i < s.len() ==> (if 65 <= #[trigger] s[i] && s[i] <= 90 {
            (s[i] + 32) as u8
        } else {
            s[i]
        }) == lit[i]
}

pub open spec fn no_at(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) != 64u8
}

pub open spec fn is_digit(c: u8) -> bool {
    48 <= c && c <= 57  // rfc-quantity: c: a character of the :scheme value, matched against DIGIT (RFC 3986 §3.1)
}

/// How many bytes at the end of `s` are digits.
pub open spec fn trailing_digits(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s.last()) {
        trailing_digits(s.drop_last()) + 1
    } else {
        0
    }
}

// RFC 9110 §4.2.1, §4.2.2: `authority` is `uri-host [ ":" port ]` (RFC 3986 §3.2; userinfo is `no_at`'s), and a
// `uri-host` holds no `:` outside an IP-literal's brackets, so the host is empty exactly when nothing precedes the port's
// `:` or there is nothing at all.
/// The authority `a` has an empty host: it is empty, or starts with the `:` of its port.
pub open spec fn empty_host(a: Seq<u8>) -> bool {
    a.len() == 0 || a[0] == 58u8
}

// RFC 9110 §9.3.6 / §7.1: a CONNECT request-target is authority-form, `uri-host ":" port`, and
// the deprecated userinfo is excluded. `port` is `1*DIGIT` here: a tunnel needs a port.
/// `uri-host ":" port` with a non-empty host, a non-empty all-digit port and no `@`. The port is
/// the maximal run of trailing digits, so the byte before it must be the `:`. All of it is an `authority` (RFC 3986 §3.2).
pub open spec fn authority_form(a: Seq<u8>) -> bool {
    port_form(a) && rfc_authority(a)
}

/// `authority_form` but for the characters of the host.
pub open spec fn port_form(a: Seq<u8>) -> bool {
    let d = trailing_digits(a);
    no_at(a) && d > 0 && d + 2 <= a.len() && a[a.len() - d - 1] == 58u8
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# If the :scheme pseudo-header field identifies a scheme that has a
//# mandatory authority component (including "http" and "https"), the
//# request MUST contain either an :authority pseudo-header field or a
//# Host header field.  If these fields are present, they MUST NOT be
//# empty.  If both fields are present, they MUST contain the same value.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# The authority MUST NOT include the
//# deprecated userinfo subcomponent for URIs of scheme "http" or
//# "https".
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.1
//# A recipient that processes such a URI
//# reference MUST reject it as invalid.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.2
//# A recipient that processes such a URI
//# reference MUST reject it as invalid.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# ":authority":  Contains the authority portion of the target URI
//# (Section 3.2 of [URI]).
/// An empty host identifier is refused with or without a port (`empty_host`), and an `:authority` RFC 3986 §3.2 does not
/// allow whatever the scheme (RFC 9114 §4.1.2: an invalid value; RFC 9110 §2.2 lets a server refuse it).
pub open spec fn authority_ok(scheme: Seq<u8>, a: Option<Seq<u8>>, h: Option<Seq<u8>>) -> bool {
    if eq_ci(scheme, lit_http()) || eq_ci(scheme, lit_https()) {
        match (a, h) {
            (None, None) => false,
            (Some(x), None) => host_given(x),
            (None, Some(y)) => host_given(y),
            (Some(x), Some(y)) => host_given(x) && x == y,
        }
    } else {
        a matches Some(x) ==> rfc_authority(x)
    }
}

/// An http or https authority: `host [ ":" port ]` with a host.
pub open spec fn host_given(x: Seq<u8>) -> bool {
    !empty_host(x) && no_at(x) && rfc_authority(x)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# ":path":  Contains the path and query parts of the target URI (the
//# "path-absolute" production and optionally a ? character (ASCII
//# 0x3f) followed by the "query" production; see Sections 3.3 and 3.4
//# of [URI].
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# An OPTIONS request that
//# does not include a path component includes the value * (ASCII
//# 0x2a) for the :path pseudo-header field; see Section 7.1 of
//# [HTTP].
/// A byte a `:path` value may hold: a VCHAR but `"`, `#`, `<` and `>`. RFC 3986 §3.3 `pchar`, `/` and §3.4 `?` allow
/// none of the excluded bytes (nor SP, HTAB or obs-text). Some VCHARs they do not allow either are still taken (open
/// row clhunt-path-bytes).
pub open spec fn path_char(c: u8) -> bool {
    0x21 <= c <= 0x7e && c != 34 && c != 35 && c != 60 && c != 62  // rfc-quantity: c: a character of the :path value, matched against pchar, "/" and "?" (RFC 3986 §3.3, §3.4)
}

pub open spec fn path_chars(s: Seq<u8>) -> bool
    decreases s.len(),
{
    s.len() == 0 || path_char(s.last()) && path_chars(s.drop_last())  // rfc-quantity: s: the :path pseudo-header field's value (RFC 9114 §4.3.1)
}

pub fn path_char_x(c: u8) -> (r: bool)
    ensures
        r == path_char(c),
{
    0x21 <= c && c <= 0x7e && c != 34 && c != 35 && c != 60 && c != 62
}

/// `path_chars` by index.
pub proof fn lemma_path_chars(s: Seq<u8>)
    ensures
        path_chars(s) == (forall|i: int| 0 <= i < s.len() ==> path_char(#[trigger] s[i])),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        lemma_path_chars(p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == s[i] by {}
        if path_chars(s) {
            assert forall|i: int| 0 <= i < s.len() implies path_char(#[trigger] s[i]) by {
                if i < p.len() {
                    assert(p[i] == s[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> path_char(#[trigger] s[i]) {
            assert(path_char(s[s.len() - 1]));
            assert forall|i: int| 0 <= i < p.len() implies path_char(#[trigger] p[i]) by {
                assert(s[i] == p[i]);
            }
        }
    }
}

/// A `:path` value for method `meth`: it starts with `/` (RFC 3986 §3.3: "path-absolute" does) and holds only
/// `path_char`s, or it is `*` and the method OPTIONS.
pub open spec fn rfc_path_ok(meth: Seq<u8>, path: Seq<u8>) -> bool {
    ||| path.len() > 0 && path[0] == 47u8 && path_chars(path)  // rfc-quantity: path: the :path pseudo-header field's value (RFC 9114 §4.3.1)
    ||| {
        &&& path.len() == 1 && path[0] == 42u8  // rfc-quantity: path: the :path pseudo-header field's value (RFC 9114 §4.3.1)
        &&& meth == lit_options()  // rfc-quantity: meth: the :method pseudo-header field's value (RFC 9114 §4.3.1)
    }
}

/// The authority handed to the application: `:authority`, else `host`, else empty.
pub open spec fn request_authority(a: Option<Seq<u8>>, h: Option<Seq<u8>>) -> Seq<u8> {
    match a {
        Some(x) => x,
        None => match h {
            Some(y) => y,
            None => Seq::empty(),
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.1
//# If a decompressed field
//# section contains multiple cookie field lines, these MUST be
//# concatenated into a single byte string using the two-byte delimiter
//# of "; " (ASCII 0x3b, 0x20) before being passed into a context other
//# than HTTP/2 or HTTP/3, such as an HTTP/1.1 connection, or a generic
//# HTTP server application.
/// Append `x` to the merged list: a cookie line after the first is joined onto the first with
/// "; ", at the first one's position.
pub open spec fn merge_step(acc: Fields, x: (Seq<u8>, Seq<u8>)) -> Fields {
    if x.0 != lit_cookie() {
        acc.push(x)
    } else {
        match find_name(acc, lit_cookie()) {
            Some(k) if 0 <= k < acc.len() => acc.update(
                k,
                (lit_cookie(), acc[k].1 + lit_semi() + x.1),
            ),
            _ => acc.push(x),
        }
    }
}

/// The regular (non-pseudo) fields in order, cookies merged.
pub open spec fn request_headers(s: Fields) -> Fields
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let t = request_headers(s.drop_last());
        if is_pseudo(s.last().0) {
            t
        } else {
            merge_step(t, s.last())
        }
    }
}

/// Σ |name| + |value| over the lines.
pub open spec fn fields_bytes(s: Fields) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        fields_bytes(s.drop_last()) + s.last().0.len() + s.last().1.len()
    }
}

/// Σ (|value| + 2) over the cookie lines: `cookie_total` plus the 2 of a delimiter the last line does not need.
pub open spec fn ctotal(s: Fields) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ctotal(s.drop_last()) + if s.last().0 == lit_cookie() {
            s.last().1.len() + 2
        } else {
            0
        }
    }
}

/// The merged cookie value's length: Σ cookie value lengths + 2·(count − 1), 0 with no cookie line.
pub open spec fn cookie_total(s: Fields) -> nat {
    if ctotal(s) >= 2 {
        (ctotal(s) - 2) as nat
    } else {
        0
    }
}

/// `build_headers`' `out` before the merge: the non-pseudo fields in order, cookie lines after the first dropped.
spec fn skel(s: Fields) -> Fields
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let t = skel(s.drop_last());
        let x = s.last();
        if is_pseudo(x.0) || (x.0 == lit_cookie() && find_name(t, lit_cookie()) is Some) {
            t
        } else {
            t.push(x)
        }
    }
}

/// The "; "-join of every cookie value, `None` with no cookie line.
spec fn cjoin(s: Fields) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        let j = cjoin(s.drop_last());
        let x = s.last();
        if x.0 == lit_cookie() {
            match j {
                None => Some(x.1),
                Some(v) => Some(v + lit_semi() + x.1),
            }
        } else {
            j
        }
    }
}

/// `skel` with the first cookie's value replaced by the join: `request_headers` in closed form
/// (`lemma_headers_join`).
spec fn joined(s: Fields) -> Fields {
    match (cjoin(s), find_name(skel(s), lit_cookie())) {
        (Some(v), Some(k)) => skel(s).update(k, (lit_cookie(), v)),
        _ => skel(s),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# All HTTP/3 requests MUST include exactly one value for the :method,
//# :scheme, and :path pseudo-header fields, unless the request is a
//# CONNECT request; see Section 4.4.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# This pseudo-header field MUST NOT be empty for "http" or "https"
//# URIs; "http" or "https" URIs that do not contain a path component
//# MUST include a value of / (ASCII 0x2f).
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//# *  The :method pseudo-header field is set to "CONNECT"
//# *  The :scheme and :path pseudo-header fields are omitted
//# *  The :authority pseudo-header field contains the host and port to
//# connect to (equivalent to the authority-form of the request-target
//# of CONNECT requests; see Section 7.1 of [HTTP]).
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//# A CONNECT request that does not conform
//# to these restrictions is malformed.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# A malformed request or response is one that is an otherwise valid
//# sequence of frames but is invalid due to:
//# *  the presence of prohibited fields or pseudo-header fields,
//# *  the absence of mandatory pseudo-header fields,
//# *  invalid values for pseudo-header fields,
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# ":path":  Contains the path and query parts of the target URI (the
//# "path-absolute" production and optionally a ? character (ASCII
//# 0x3f) followed by the "query" production; see Sections 3.3 and 3.4
//# of [URI].
/// Any violation is `Err(H3_MESSAGE_ERROR)`. An invalid pseudo-header value is refused whatever the scheme (§4.1.2): a
/// `:method` that is no `token` (RFC 9110 §9.1, `rfc_token`), a `:path` that is neither "path-absolute" nor an OPTIONS
/// request's `*` (`rfc_path_ok`), a `:scheme` RFC 3986 §3.1 does not allow (`rfc_scheme`).
pub open spec fn rfc_validate_request(f: Fields) -> Result<SpecRequestHead, u64> {
    if !common_ok(f) {
        Err(H3_MESSAGE_ERROR)
    } else {
        let a = lookup(f, lit_authority());
        match lookup(f, lit_method()) {
            None => Err(H3_MESSAGE_ERROR),
            Some(meth) => if meth == lit_connect() {
                match (lookup(f, lit_scheme()), lookup(f, lit_path()), a) {
                    (None, None, Some(auth)) if authority_form(auth) => Ok(
                        SpecRequestHead::Connect { authority: auth },
                    ),
                    _ => Err(H3_MESSAGE_ERROR),
                }
            } else {
                let h = lookup(f, lit_host());
                match (lookup(f, lit_scheme()), lookup(f, lit_path())) {
                    (Some(scheme), Some(path)) => if rfc_token(meth) && rfc_scheme(scheme)
                        && rfc_path_ok(meth, path) && authority_ok(scheme, a, h) {
                        Ok(
                            SpecRequestHead::Request(
                                SpecRequest {
                                    method: meth,
                                    scheme,
                                    authority: request_authority(a, h),
                                    path,
                                    headers: request_headers(f),
                                },
                            ),
                        )
                    } else {
                        Err(H3_MESSAGE_ERROR)
                    },
                    _ => Err(H3_MESSAGE_ERROR),
                }
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# Pseudo-header fields MUST NOT appear in trailer sections.
/// TE is connection-specific here: RFC 9114 §4.2 allows it only in a request header.
pub open spec fn rfc_validate_trailers(f: Fields) -> bool {
    forall|i: int|
        0 <= i < f.len() ==> !is_pseudo((#[trigger] f[i]).0) && valid_field_name(f[i].0)
            && valid_field_value(f[i].1) && !conn_specific(f[i].0) && f[i].0 != lit_te()
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# Pseudo-header fields defined for requests MUST NOT appear in
//# responses; pseudo-header fields defined for responses MUST NOT
//# appear in requests.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
//# An endpoint MUST NOT generate
//# an HTTP/3 field section containing connection-specific fields; any
//# message containing connection-specific fields MUST be treated as
//# malformed.
/// A response we may encode. `:status` is added by the encoder, so no header may be a
/// pseudo-header, and TE is connection-specific outside a request header (RFC 9114 §4.2).
/// Name and value lengths are `encode_field_section`'s precondition.
pub open spec fn resp_header_ok(h: (Seq<u8>, Seq<u8>)) -> bool {
    valid_field_name(h.0) && !is_pseudo(h.0) && valid_field_value(h.1) && !conn_specific(h.0)
        && h.0 != lit_te() && h.0.len() <= PREFIX_INT_MAX && h.1.len() <= PREFIX_INT_MAX
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# A request or response that is defined as having content when it
//# contains a Content-Length header field (Section 8.6 of [HTTP]) is
//# malformed if the value of the Content-Length header field does not
//# equal the sum of the DATA frame lengths received.
// RFC 9110 §8.6: "A server MUST NOT send a Content-Length header field in any response with
// a status code of 1xx (Informational) or 204 (No Content)." A response to HEAD (§9.3.2) and a
// 304 (§15.4.5) may carry the content-length a GET / 200 would have had; its syntax
// (`1*DIGIT`) still binds (§2.2).
/// A `content-length` header, if that is what `h` is: none on a 204; a valid value always;
/// equal to `body_len` except on a HEAD response or a 304.
pub open spec fn resp_cl_ok(h: (Seq<u8>, Seq<u8>), body_len: int, status: u16, head: bool) -> bool {
    resp_cl_ok_f(h, body_len, status, head, true)
}

/// `resp_cl_ok` for a response whose body is sent in pieces (`fin` false: the body is the first piece, the rest follows
/// in `send_body` calls, so the content-length is not compared with it; ruling CIFH-R1, as quiche's `send_response`
/// and quinn's `send_response` do not compare it either).
pub open spec fn resp_cl_ok_f(h: (Seq<u8>, Seq<u8>), body_len: int, status: u16, head: bool, fin: bool) -> bool {
    h.0 == lit_content_length() ==> status != 204 && cl_valid(h.1) && (head || status == 304 || !fin
        || digits_val(h.1) == body_len)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A response MAY consist of multiple messages when and only when one or
//# more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
//# final response to the same request.
/// A final response we may send (`head`: it answers a HEAD request): status 200-599 (an
/// interim 1xx is never the whole response; HTTP/3 has no 101, RFC 9114 §4.5), valid headers,
/// content-length as `resp_cl_ok` allows, and no content for HEAD, 204, 205 or 304 (RFC 9110
/// §9.3.2, §15.3.5, §15.3.6, §15.4.5).
pub open spec fn valid_response(r: SpecResponse, head: bool) -> bool {
    valid_response_f(r, head, true)
}

// RFC 9110 §15.3.5: "A 204 response is terminated by the end of the header section; it cannot contain content or trailers."
// §15.4.5 says the same of a 304; §15.3.6 forbids content in a 205 (cited at `send_body_ensures_b`).
/// A response with status `s` carries no content, whatever the request's method.
pub open spec fn status_no_content(s: u16) -> bool {
    s == 204 || s == 205 || s == 304
}

/// `valid_response` for a response sent in pieces when `fin` is false (`resp_cl_ok_f`).
pub open spec fn valid_response_f(r: SpecResponse, head: bool, fin: bool) -> bool {
    &&& 200 <= r.status <= 599
    &&& forall|i: int|
        0 <= i < r.headers.len() ==> resp_header_ok(#[trigger] r.headers[i]) && resp_cl_ok_f(
            r.headers[i],
            r.body.len() as int,
            r.status,
            head,
            fin,
        )
    &&& (head || r.status == 204 || r.status == 205 || r.status == 304) ==> r.body.len() == 0
}

// =============================================================================
// Exec twins
// =============================================================================

pub fn status_no_content_x(s: u16) -> (r: bool)
    ensures
        r == status_no_content(s),
{
    s == 204 || s == 205 || s == 304
}

/// The per-line cost constant of `find_first` and `count_x` (a compare with a literal of at most 17 bytes).
#[verifier::inline]
spec fn c_find() -> nat {
    19
}

fn find_first(fields: &[FieldLine], lit: &[u8]) -> (r: (Option<usize>, Ghost<nat>))
    requires
        lit@.len() <= 17,
    ensures
        match r.0 {
            Some(k) => k < fields.len() && find_name(fields_view(fields@), lit@) == Some(k as int),
            None => find_name(fields_view(fields@), lit@) == None::<int>,
        },
        r.1@ <= c_find() * fields@.len() + 1,
{
    let mut i = 0;
    let mut r: Option<usize> = None;
    let ghost mut work: nat = 1;
    while i < fields.len()
        invariant
            i <= fields.len(),
            lit@.len() <= 17,
            match r {
                Some(k) => k < i && find_name(fields_view(fields@).take(i as int), lit@) == Some(
                    k as int,
                ),
                None => find_name(fields_view(fields@).take(i as int), lit@) == None::<int>,
            },
            work <= c_find() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            let t = fields_view(fields@).take(i as int + 1);
            assert(t.drop_last() =~= fields_view(fields@).take(i as int));
            assert(t.last() == fields@[i as int]@);
        }
        if r.is_none() {
            let (e, Ghost(ce)) = eq_bytes_w(&fields[i].name, lit);
            if e {
                r = Some(i);
            }
            proof {
                work = work + ce;
            }
        }
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(fields_view(fields@).take(fields.len() as int) =~= fields_view(fields@));
    (r, Ghost(work))
}

fn count_x(fields: &[FieldLine], lit: &[u8]) -> (r: (usize, Ghost<nat>))
    requires
        lit@.len() <= 17,
    ensures
        r.0 == count_name(fields_view(fields@), lit@),
        r.1@ <= c_find() * fields@.len() + 1,
{
    let mut i = 0;
    let mut c: usize = 0;
    let ghost mut work: nat = 1;
    while i < fields.len()
        invariant
            i <= fields.len(),
            lit@.len() <= 17,
            c <= i,
            c == count_name(fields_view(fields@).take(i as int), lit@),
            work <= c_find() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            let t = fields_view(fields@).take(i as int + 1);
            assert(t.drop_last() =~= fields_view(fields@).take(i as int));
            assert(t.last() == fields@[i as int]@);
        }
        let (e, Ghost(ce)) = eq_bytes_w(&fields[i].name, lit);
        if e {
            c += 1;
        }
        i += 1;
        proof {
            work = work + ce + 1;
        }
    }
    assert(fields_view(fields@).take(fields.len() as int) =~= fields_view(fields@));
    (c, Ghost(work))
}

fn is_pseudo_x(n: &[u8]) -> (r: bool)
    ensures
        r == is_pseudo(n@),
{
    n.len() > 0 && n[0] == 58
}

/// The four compares and their literals (29 bytes written).
fn is_request_pseudo_x(n: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == request_pseudo(n@),
        r.1@ <= 62,
{
    let (a, Ghost(w1)) = eq_bytes_w(n, &x_method());
    let (b, Ghost(w2)) = eq_bytes_w(n, &x_scheme());
    let (c, Ghost(w3)) = eq_bytes_w(n, &x_authority());
    let (d, Ghost(w4)) = eq_bytes_w(n, &x_path());
    (a || b || c || d, Ghost(w1 + w2 + w3 + w4 + 29))
}

/// The cost constant of `is_conn_specific_x_w`: five compares and their literals (60 bytes written).
#[verifier::inline]
spec fn c_conn() -> nat {
    125
}

fn is_conn_specific_x_w(n: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == conn_specific(n@),
        r.1@ <= c_conn(),
{
    let (a, Ghost(w1)) = eq_bytes_w(n, &x_connection());
    let (b, Ghost(w2)) = eq_bytes_w(n, &x_keep_alive());
    let (c, Ghost(w3)) = eq_bytes_w(n, &x_proxy_connection());
    let (d, Ghost(w4)) = eq_bytes_w(n, &x_transfer_encoding());
    let (e, Ghost(w5)) = eq_bytes_w(n, &x_upgrade());
    (a || b || c || d || e, Ghost(w1 + w2 + w3 + w4 + w5 + 60))
}

fn is_conn_specific_x(n: &[u8]) -> (r: bool)
    ensures
        r == conn_specific(n@),
{
    is_conn_specific_x_w(n).0
}

/// One more line of `s.take(i)`.
proof fn lemma_fb_take(s: Fields, i: int)
    requires
        0 <= i < s.len(),
    ensures
        fields_bytes(s.take(i + 1)) == fields_bytes(s.take(i)) + s[i].0.len() + s[i].1.len(),
        fields_bytes(s.take(i + 1)) <= fields_bytes(s),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
    lemma_take_le(s, i + 1);
}

/// A line's bytes are within the whole.
proof fn lemma_fb_elem(s: Fields, k: int)
    requires
        0 <= k < s.len(),
    ensures
        s[k].0.len() + s[k].1.len() <= fields_bytes(s),
    decreases s.len(),
{
    if k < s.len() - 1 {
        lemma_fb_elem(s.drop_last(), k);
    }
}

/// The per-line cost constant of `syntax_ok_x`: the pseudo-header compares (62) and the step, plus the bytes checked.
#[verifier::inline]
spec fn c_syn() -> nat {
    65
}

fn syntax_ok_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == fields_syntax_ok(fields_view(fields@)),
        r.1@ <= c_syn() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> (request_pseudo((#[trigger] fv[k]).0) || valid_field_name(fv[k].0))
                    && valid_field_value(fv[k].1),
            work <= c_syn() * (fields_bytes(fv.take(i as int)) + i) + 1,
        decreases fields.len() - i,
    {
        let ghost w_it: nat = work;
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        let (p, Ghost(w1)) = is_request_pseudo_x(&f.name);
        let (nm, Ghost(w2)) = if p {
            (p, Ghost(0))
        } else {
            field_name_ok_w(&f.name)
        };
        let (vl, Ghost(w3)) = field_value_ok_w(&f.value);
        proof {
            work = work + w1 + w2 + w3 + 1;
        }
        if !((p || nm) && vl) {
            proof {
                // the iteration's charges are in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid(w_it, w1 + w2 + w3 + 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    (true, Ghost(work))
}

fn pseudo_first_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == pseudo_first(fields_view(fields@)),
        r.1@ <= fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let mut seen = false;
    let mut i = 0;
    let ghost mut work: nat = 1;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            work == i + 1,
            seen == exists|k: int| 0 <= k < i && !is_pseudo((#[trigger] fv[k]).0),
            forall|a: int, b: int|
                0 <= a < b < i && !is_pseudo((#[trigger] fv[a]).0) ==> !is_pseudo(
                    (#[trigger] fv[b]).0,
                ),
        decreases fields.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        proof {
            assert(fv[i as int] == fields@[i as int]@);
        }
        let p = is_pseudo_x(&fields[i].name);
        if p && seen {
            proof {
                let a = choose|k: int| 0 <= k < i && !is_pseudo((#[trigger] fv[k]).0);
                assert(!pseudo_first(fv)) by {
                    if pseudo_first(fv) {
                        assert(0 <= a < i as int && !is_pseudo(fv[a].0));
                    }
                }
            }
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        if !p {
            seen = true;
        }
        i += 1;
    }
    (true, Ghost(work))
}

/// The cost constant of `pseudo_once_x`: five counts and their literals (33 bytes written).
#[verifier::inline]
spec fn c_once() -> nat {
    95
}

fn pseudo_once_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == pseudo_once(fields_view(fields@)),
        r.1@ <= c_once() * (fields@.len() + 1),
{
    let (a, Ghost(w1)) = count_x(fields, &x_method());
    let (b, Ghost(w2)) = count_x(fields, &x_scheme());
    let (c, Ghost(w3)) = count_x(fields, &x_authority());
    let (d, Ghost(w4)) = count_x(fields, &x_path());
    let (e, Ghost(w5)) = count_x(fields, &x_host());
    (a <= 1 && b <= 1 && c <= 1 && d <= 1 && e <= 1, Ghost(w1 + w2 + w3 + w4 + w5 + 33))
}

/// The per-line cost constant of `no_conn_x`: `is_conn_specific_x_w` (125), the `te` and `trailers` compares and
/// literals (22), and the step.
#[verifier::inline]
spec fn c_noconn() -> nat {
    148
}

fn no_conn_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == no_conn_fields(fields_view(fields@)),
        r.1@ <= c_noconn() * fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> !conn_specific((#[trigger] fv[k]).0) && (fv[k].0 == lit_te()
                    ==> fv[k].1 == lit_trailers()),
            work <= c_noconn() * i + 1,
        decreases fields.len() - i,
    {
        let ghost w_it: nat = work;
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
        }
        let (cs, Ghost(w1)) = is_conn_specific_x_w(&f.name);
        let (te, Ghost(w2)) = eq_bytes_w(&f.name, &x_te());
        let (tr, Ghost(w3)) = eq_bytes_w(&f.value, &x_trailers());
        proof {
            work = work + w1 + w2 + w3 + 11;
        }
        if cs || (te && !tr) {
            proof {
                // the iteration's charges are in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid(w_it, w1 + w2 + w3 + 11, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

proof fn lemma_digits_nonneg(s: Seq<u8>)
    ensures
        digits_val(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_digits_nonneg(s.drop_last());
    }
}

proof fn lemma_digits_mono(s: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        digits_val(s.take(i)) <= digits_val(s.take(j)),
    decreases j - i,
{
    if i < j {
        lemma_digits_mono(s, i, j - 1);
        lemma_digits_nonneg(s.take(j - 1));
        assert(s.take(j).drop_last() =~= s.take(j - 1));
    }
}

/// The value of a `Content-Length` field value; `None` when it is not 1*DIGIT or overflows `u64`.
fn parse_cl_w(v: &[u8]) -> (r: (Option<u64>, Ghost<nat>))
    ensures
        match r.0 {
            Some(x) => cl_valid(v@) && x as int == digits_val(v@),
            None => !cl_valid(v@),
        },
        r.1@ <= v@.len() + 1,
{
    let mut acc: u64 = 0;
    let mut i = 0;
    let ghost mut work: nat = 1;
    while i < v.len()
        invariant
            i <= v.len(),
            work == i + 1,
            forall|k: int| 0 <= k < i ==> 48 <= #[trigger] v@[k] && v@[k] <= 57,
            acc as int == digits_val(v@.take(i as int)),
        decreases v.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        let b = v[i];
        if b < 48 || b > 57 {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (None, Ghost(work));
        }
        let d = (b - 48) as u64;
        proof {
            assert(v@.take(i as int + 1).drop_last() =~= v@.take(i as int));
        }
        if acc > (u64::MAX - d) / 10 {
            proof {
                assert(acc as int * 10 + d as int >= 0x1_0000_0000_0000_0000);
                lemma_digits_mono(v@, i as int + 1, v@.len() as int);
                assert(v@.take(v@.len() as int) =~= v@);
            }
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (None, Ghost(work));
        }
        acc = acc * 10 + d;
        i += 1;
    }
    assert(v@.take(v.len() as int) =~= v@);
    if v.len() == 0 {
        (None, Ghost(work))
    } else {
        (Some(acc), Ghost(work))
    }
}

/// The value of a `Content-Length` field value; `None` when it is not 1*DIGIT or overflows `u64`.
fn parse_cl(v: &[u8]) -> (r: Option<u64>)
    ensures
        match r {
            Some(x) => cl_valid(v@) && x as int == digits_val(v@),
            None => !cl_valid(v@),
        },
{
    parse_cl_w(v).0
}

/// The cost constant of `cl_ok_x`: `find_first` (19 per line), then per line the step, the `content-length` literal
/// and compare (29) and, on a match, the parse and the value compare (one unit per value byte each).
#[verifier::inline]
spec fn c_clok() -> nat {
    51
}

fn cl_ok_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == cl_ok(fields_view(fields@)),
        r.1@ <= c_clok() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let (first, Ghost(w0)) = find_first(fields, &x_content_length());
    proof {
        lemma_find_name(fv, lit_content_length());
    }
    let k = match first {
        None => return (true, Ghost(w0 + 14)),
        Some(k) => k,
    };
    proof {
        assert(fv[k as int] == fields@[k as int]@);
    }
    let ghost mut work: nat = w0 + 14;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            k < fields.len(),
            fv == fields_view(fields@),
            find_name(fv, lit_content_length()) == Some(k as int),
            lookup(fv, lit_content_length()) == Some(fv[k as int].1),
            forall|j: int|
                0 <= j < i && (#[trigger] fv[j]).0 == lit_content_length() ==> cl_valid(fv[j].1)
                    && fv[j].1 == fv[k as int].1,
            work <= c_find() * fields.len() + 15 + 32 * i + 2 * fields_bytes(fv.take(i as int)),
        decreases fields.len() - i,
    {
        let ghost w_it: nat = work;
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        let (e, Ghost(we)) = eq_bytes_w(&f.name, &x_content_length());
        proof {
            work = work + we + 15;
        }
        if e {
            let (pc, Ghost(wp)) = parse_cl_w(&f.value);
            let ghost mut cq: nat = 0;
            let ok = match pc {
                Some(_) => {
                    let (q, Ghost(wq)) = eq_bytes_w(&f.value, &fields[k].value);
                    proof {
                        cq = wq;
                        work = work + wq;
                    }
                    q
                },
                None => false,
            };
            proof {
                work = work + wp;
            }
            if !ok {
                proof {
                    // the iteration's charges are in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid(w_it, we + 15 + cq + wp, work);
                }
                return (false, Ghost(work));
            }
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    (true, Ghost(work))
}

/// The cost constant of `common_ok_x`: its five checks' constants summed.
#[verifier::inline]
spec fn c_common() -> nat {
    360
}

fn common_ok_x(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == common_ok(fields_view(fields@)),
        r.1@ <= c_common() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let (a, Ghost(w1)) = syntax_ok_x(fields);
    if !a {
        return (false, Ghost(w1));
    }
    let (b, Ghost(w2)) = pseudo_first_x(fields);
    if !b {
        return (false, Ghost(w1 + w2));
    }
    let (c, Ghost(w3)) = pseudo_once_x(fields);
    if !c {
        return (false, Ghost(w1 + w2 + w3));
    }
    let (d, Ghost(w4)) = no_conn_x(fields);
    if !d {
        return (false, Ghost(w1 + w2 + w3 + w4));
    }
    let (e, Ghost(w5)) = cl_ok_x(fields);
    (e, Ghost(w1 + w2 + w3 + w4 + w5))
}

spec fn opt_view(o: Option<&[u8]>) -> Option<Seq<u8>> {
    match o {
        Some(x) => Some(x@),
        None => None,
    }
}

fn value_at(fields: &[FieldLine], i: Option<usize>) -> (r: Option<&[u8]>)
    requires
        match i {
            Some(k) => k < fields.len(),
            None => true,
        },
    ensures
        opt_view(r) == match i {
            Some(k) => Some(fields@[k as int].value@),
            None => None::<Seq<u8>>,
        },
{
    match i {
        Some(k) => Some(fields[k].value.as_slice()),
        None => None,
    }
}

fn eq_ci_x(s: &[u8], lit: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == eq_ci(s@, lit@),
        r.1@ <= s@.len() + 1,
        r.1@ <= lit@.len() + 1,
{
    if s.len() != lit.len() {
        return (false, Ghost(1));
    }
    let mut i = 0;
    let ghost mut work: nat = 1;
    while i < s.len()
        invariant
            i <= s.len(),
            work == i + 1,
            s@.len() == lit@.len(),
            forall|k: int|
                0 <= k < i ==> (if 65 <= #[trigger] s@[k] && s@[k] <= 90 {
                    (s@[k] + 32) as u8
                } else {
                    s@[k]
                }) == lit@[k],
        decreases s.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        let c = if 65 <= s[i] && s[i] <= 90 {
            s[i] + 32
        } else {
            s[i]
        };
        if c != lit[i] {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

/// A scheme we serve: "http" or "https", case-insensitively (RFC 3986 §3.1).
pub open spec fn http_scheme(s: Seq<u8>) -> bool {
    eq_ci(s, lit_http()) || eq_ci(s, lit_https())
}

/// Costs two `eq_ci_x` against the 4- and 5-byte literals (at most 5 + 6) and the literals' 9 byte writes.
pub fn is_http_scheme(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == http_scheme(s@),
        r.1@ <= 20,
{
    let (a, Ghost(ca)) = eq_ci_x(s, &x_http());
    if a {
        return (true, Ghost(4 + ca));
    }
    let (b, Ghost(cb)) = eq_ci_x(s, &x_https());
    (b, Ghost(9 + ca + cb))
}

fn no_at_x(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == no_at(s@),
        r.1@ <= s@.len() + 1,
{
    let mut i = 0;
    let ghost mut work: nat = 1;
    while i < s.len()
        invariant
            i <= s.len(),
            work == i + 1,
            forall|k: int| 0 <= k < i ==> (#[trigger] s@[k]) != 64u8,
        decreases s.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        if s[i] == 64 {
            proof {
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

proof fn lemma_trailing_digits(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
        forall|k: int| i <= k < s.len() ==> is_digit(#[trigger] s[k]),
        i == 0 || !is_digit(s[i - 1]),
    ensures
        trailing_digits(s) == s.len() - i,
    decreases s.len(),
{
    if s.len() > i {
        assert forall|k: int| i <= k < s.drop_last().len() implies is_digit(
            #[trigger] s.drop_last()[k],
        ) by {
            assert(s.drop_last()[k] == s[k]);
        }
        if i > 0 {
            assert(s.drop_last()[i - 1] == s[i - 1]);
        }
        lemma_trailing_digits(s.drop_last(), i);
    }
}

fn port_form_x(a: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == port_form(a@),
        r.1@ <= 2 * a@.len() + 2,
{
    let mut i = a.len();
    let ghost mut work: nat = 1;
    while i > 0 && 48 <= a[i - 1] && a[i - 1] <= 57
        invariant
            i <= a.len(),
            work == a.len() - i + 1,
            forall|k: int| i <= k < a.len() ==> is_digit(#[trigger] a@[k]),
        decreases i,
    {
        i -= 1;
        proof {
            work = work + 1;
        }
    }
    proof {
        lemma_trailing_digits(a@, i as int);
    }
    if i < a.len() && i >= 2 && a[i - 1] == 58 {
        let (na, Ghost(wn)) = no_at_x(a);
        (na, Ghost(work + wn))
    } else {
        (false, Ghost(work))
    }
}

/// `s` through the automaton of `uri`.
fn uri_x(s: &[u8]) -> (r: (Uri, Ghost<nat>))
    ensures
        uri_ok(r.0, s@),
        r.1@ == s@.len() + 1,
{
    let mut u = uri_new();
    let mut i = 0;
    let ghost mut work: nat = 1;
    assert(s@.take(0) =~= Seq::empty());
    while i < s.len()
        invariant
            i <= s.len(),
            work == i + 1,
            uri_ok(u, s@.take(i as int)),
        decreases s.len() - i,
    {
        proof {
            work = work + 1;
            assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
        }
        uri_push(&mut u, s[i], Ghost(s@.take(i as int)));
        i += 1;
    }
    assert(s@.take(s@.len() as int) =~= s@);
    (u, Ghost(work))
}

fn authority_x(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rfc_authority(s@),
        r.1@ == s@.len() + 1,
{
    let (u, w) = uri_x(s);
    (uri_is_authority(&u, Ghost(s@)), w)
}

fn scheme_x(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rfc_scheme(s@),
        r.1@ == s@.len() + 1,
{
    let (u, w) = uri_x(s);
    (uri_is_scheme(&u, Ghost(s@)), w)
}

fn authority_form_x(a: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == authority_form(a@),
        r.1@ <= 3 * a@.len() + 3,
{
    let (p, Ghost(wp)) = port_form_x(a);
    if p {
        let (u, Ghost(wu)) = authority_x(a);
        (u, Ghost(wp + wu))
    } else {
        (false, Ghost(wp))
    }
}

fn host_given_x(x: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == host_given(x@),
        r.1@ <= 2 * x@.len() + 2,
{
    if x.len() > 0 && x[0] != 58 {
        let (na, Ghost(wn)) = no_at_x(x);
        if na {
            let (u, Ghost(wu)) = authority_x(x);
            (u, Ghost(wn + wu))
        } else {
            (false, Ghost(wn))
        }
    } else {
        (false, Ghost(0))
    }
}

/// A present value's length, 0 when absent.
spec fn olen(o: Option<Seq<u8>>) -> nat {
    match o {
        Some(x) => x.len(),
        None => 0,
    }
}

/// The longer of two present values' lengths.
#[verifier::inline]
spec fn omax(a: Option<&[u8]>, h: Option<&[u8]>) -> nat {
    if olen(opt_view(a)) >= olen(opt_view(h)) { olen(opt_view(a)) } else { olen(opt_view(h)) }
}

fn authority_ok_x(scheme: &[u8], a: Option<&[u8]>, h: Option<&[u8]>) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == authority_ok(scheme@, opt_view(a), opt_view(h)),
        r.1@ <= 3 * omax(a, h) + 26,
{
    hide(host_given);
    let (e1, Ghost(w1)) = eq_ci_x(scheme, &x_http());
    let (e2, Ghost(w2)) = eq_ci_x(scheme, &x_https());
    let ghost w: nat = w1 + w2 + 9;
    if !(e1 || e2) {
        return match a {
            Some(x) => {
                let (u, Ghost(wu)) = authority_x(x);
                (u, Ghost(w + wu))
            },
            None => (true, Ghost(w)),
        };
    }
    match (a, h) {
        (None, None) => (false, Ghost(w)),
        (Some(x), None) => {
            let (g, Ghost(wg)) = host_given_x(x);
            (g, Ghost(w + wg))
        },
        (None, Some(y)) => {
            let (g, Ghost(wg)) = host_given_x(y);
            (g, Ghost(w + wg))
        },
        (Some(x), Some(y)) => {
            let (eq, Ghost(we)) = eq_bytes_w(x, y);
            if eq {
                let (g, Ghost(wg)) = host_given_x(x);
                (g, Ghost(w + we + wg))
            } else {
                (false, Ghost(w + we))
            }
        },
    }
}

fn request_authority_x(a: Option<&[u8]>, h: Option<&[u8]>) -> (r: (Vec<u8>, Ghost<nat>))
    ensures
        r.0@ == request_authority(opt_view(a), opt_view(h)),
        r.1@ <= 2 * (olen(opt_view(a)) + olen(opt_view(h))) + 1,
{
    match a {
        Some(x) => copy_bytes(x),
        None => match h {
            Some(y) => copy_bytes(y),
            None => (Vec::new(), Ghost(1)),
        },
    }
}

/// Names are unchanged by `update`, so the position of the first `name` stays put.
proof fn lemma_find_name_update(s: Fields, k: int, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    requires
        0 <= k < s.len(),
        x.0 == s[k].0,
    ensures
        find_name(s.update(k, x), name) == find_name(s, name),
    decreases s.len(),
{
    let u = s.update(k, x);
    if k < s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last().update(k, x));
        lemma_find_name_update(s.drop_last(), k, x, name);
    } else {
        assert(u.drop_last() =~= s.drop_last());
    }
}

/// `fields_bytes` of a line followed by `rest`.
proof fn lemma_fields_bytes_prepend(x: (Seq<u8>, Seq<u8>), rest: Fields)
    ensures
        fields_bytes(seq![x] + rest) == x.0.len() + x.1.len() + fields_bytes(rest),
    decreases rest.len(),
{
    if rest.len() > 0 {
        assert((seq![x] + rest).drop_last() =~= seq![x] + rest.drop_last());
        assert((seq![x] + rest).last() == rest.last());
        lemma_fields_bytes_prepend(x, rest.drop_last());
    } else {
        let e = Seq::<(Seq<u8>, Seq<u8>)>::empty();
        assert((seq![x] + rest).drop_last() =~= e);
        assert((seq![x] + rest).last() == x);
        assert(fields_bytes(e) == 0);
        assert(rest =~= e);
    }
}

/// The lines the bounded decoder accepts fit its budget (RFC 9114 §4.2.2's size, Σ(|name| + |value| + 32)).
proof fn lemma_lines_size(b: Seq<u8>, left: u64)
    ensures
        rfc_field_lines_bounded(b, left) matches Ok(f) ==> fields_bytes(f) + 32 * f.len() <= left,
    decreases b.len(),
{
    if b.len() == 0 {
        assert(fields_bytes(Seq::<(Seq<u8>, Seq<u8>)>::empty()) == 0);
    } else {
        lemma_field_line_consumed(b);
        if let Some((f, c)) = rfc_field_line(b) {
            if field_line_size(f) <= left {
                let l2 = (left - field_line_size(f)) as u64;
                lemma_lines_size(b.skip(c as int), l2);
                if let Ok(rest) = rfc_field_lines_bounded(b.skip(c as int), l2) {
                    lemma_fields_bytes_prepend(f, rest);
                }
            }
        }
    }
}

/// A field section the bounded decoder accepts meets `validate_request`'s size precondition.
pub proof fn lemma_section_size(b: Seq<u8>, budget: u64)
    ensures
        rfc_decode_field_section_bounded(b, budget) matches Ok(f) ==> fields_bytes(f) + 32 * f.len() <= budget,
{
    if let Some(c) = rfc_section_start(b) {
        lemma_lines_size(b.skip(c as int), budget);
    }
}

/// The bounded decoder's lines take at least one encoded byte each and decode to at most 76 bytes per byte
/// (`lemma_line_expansion`), so their bytes and count are at most 77 per encoded byte.
proof fn lemma_lines_expansion(b: Seq<u8>, left: u64)
    ensures
        rfc_field_lines_bounded(b, left) matches Ok(f) ==> fields_bytes(f) + f.len() <= 77 * b.len(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(fields_bytes(Seq::<(Seq<u8>, Seq<u8>)>::empty()) == 0);
    } else {
        lemma_field_line_consumed(b);
        lemma_line_expansion(b);
        if let Some((f, c)) = rfc_field_line(b) {
            if field_line_size(f) <= left {
                let l2 = (left - field_line_size(f)) as u64;
                lemma_lines_expansion(b.skip(c as int), l2);
                if let Ok(rest) = rfc_field_lines_bounded(b.skip(c as int), l2) {
                    lemma_fields_bytes_prepend(f, rest);
                }
            }
        }
    }
}

/// A field section the bounded decoder accepts decodes to at most 77 bytes and lines per encoded byte: what
/// `headers_frame` charges for validating it.
pub proof fn lemma_section_expansion(b: Seq<u8>, budget: u64)
    ensures
        rfc_decode_field_section_bounded(b, budget) matches Ok(f) ==> fields_bytes(f) + f.len() <= 77 * b.len(),
{
    if let Some(c) = rfc_section_start(b) {
        crate::qpack::int::lemma_prefix_int_consumed(8, b);
        if let crate::qpack::int::PrefixIntSpec::Value { consumed: c1, .. } = crate::qpack::int::rfc_prefix_int(8, b) {
            crate::qpack::int::lemma_prefix_int_consumed(7, b.skip(c1 as int));
        }
        lemma_lines_expansion(b.skip(c as int), budget);
    }
}

/// One field line copied into exact buffers: two allocations, one unit per byte.
fn copy_line(f: &FieldLine) -> (r: (FieldLine, Ghost<nat>))
    ensures
        r.0@ == f@,
        r.1@ == 2 * (f.name@.len() + f.value@.len()) + 2,
{
    let mut n = CapVec::new(f.name.len());
    let Ghost(cn) = n.push_slice(f.name.as_slice());
    let mut v = CapVec::new(f.value.len());
    let Ghost(cv) = v.push_slice(f.value.as_slice());
    assert(n@ =~= f.name@);
    assert(v@ =~= f.value@);
    // the two allocations and their zero-fills (ruling R8), then the copies
    (FieldLine { name: n.into_vec(), value: v.into_vec() }, Ghost(cn + cv + 2 + f.name@.len() + f.value@.len()))
}

proof fn lemma_cookie_not_pseudo()
    ensures
        !is_pseudo(lit_cookie()),
{
    assert(lit_cookie()[0] == 99u8);
}

/// The first `name` in `s.push(x)`.
pub(crate) proof fn lemma_find_name_push(s: Fields, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    ensures
        find_name(s.push(x), name) == match find_name(s, name) {
            Some(k) => Some(k),
            None => if x.0 == name {
                Some(s.len() as int)
            } else {
                None
            },
        },
{
    assert(s.push(x).drop_last() =~= s);
}

/// A prefix is no larger.
proof fn lemma_take_le(s: Fields, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        fields_bytes(s.take(i)) <= fields_bytes(s),
        ctotal(s.take(i)) <= ctotal(s),
    decreases s.len(),
{
    if i < s.len() {
        assert(s.take(i) =~= s.drop_last().take(i));
        lemma_take_le(s.drop_last(), i);
    } else {
        assert(s.take(i) =~= s);
    }
}

/// `ctotal` is at most the field bytes plus 2 per line.
proof fn lemma_ctotal_le(s: Fields)
    ensures
        ctotal(s) <= fields_bytes(s) + 2 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ctotal_le(s.drop_last());
    }
}

/// `skel` has a cookie exactly when there is a cookie line; the join's length is `ctotal - 2`.
proof fn lemma_skel_cookie(s: Fields)
    ensures
        (find_name(skel(s), lit_cookie()) is Some) == (cjoin(s) is Some),
        cjoin(s) is Some ==> cjoin(s)->0.len() + 2 == ctotal(s),
        cjoin(s) is None ==> ctotal(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        let x = s.last();
        lemma_skel_cookie(t);
        lemma_cookie_not_pseudo();
        if !is_pseudo(x.0) && !(x.0 == lit_cookie() && find_name(skel(t), lit_cookie()) is Some) {
            lemma_find_name_push(skel(t), x, lit_cookie());
        }
    }
}

/// D5: `request_headers` in closed form, its cookie (if any) where `skel`'s first cookie is.
proof fn lemma_headers_join(s: Fields)
    ensures
        request_headers(s) == joined(s),
        find_name(request_headers(s), lit_cookie()) == find_name(skel(s), lit_cookie()),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        let x = s.last();
        lemma_headers_join(t);
        lemma_skel_cookie(t);
        lemma_skel_cookie(s);
        lemma_cookie_not_pseudo();
        let st = skel(t);
        lemma_find_name(st, lit_cookie());
        if is_pseudo(x.0) {
        } else if x.0 != lit_cookie() {
            // skel(s) = st.push(x): the first cookie keeps its index, and an update commutes with the push.
            assert(skel(s) == st.push(x));
            assert(skel(s).drop_last() =~= st);
            match (cjoin(t), find_name(st, lit_cookie())) {
                (Some(v), Some(k)) => {
                    let u = st.update(k, (lit_cookie(), v));
                    lemma_find_name_update(st, k, (lit_cookie(), v), lit_cookie());
                    assert(u.push(x).drop_last() =~= u);
                    assert(u.push(x) =~= st.push(x).update(k, (lit_cookie(), v)));
                },
                _ => {
                    assert(st.push(x).drop_last() =~= st);
                },
            }
        } else {
            match (cjoin(t), find_name(st, lit_cookie())) {
                (Some(v), Some(k)) => {
                    // A later cookie: merge_step updates the first one in place.
                    let u = st.update(k, (lit_cookie(), v));
                    lemma_find_name_update(st, k, (lit_cookie(), v), lit_cookie());
                    assert(skel(s) == st);
                    assert(u.update(k, (lit_cookie(), u[k].1 + lit_semi() + x.1)) =~= st.update(
                        k,
                        (lit_cookie(), v + lit_semi() + x.1),
                    ));
                },
                _ => {
                    // The first cookie: pushed, and the join is its own value.
                    assert(skel(s) == st.push(x));
                    assert(skel(s).drop_last() =~= st);
                    assert(find_name(skel(s), lit_cookie()) == Some(st.len() as int));
                    assert(skel(s).update(st.len() as int, (lit_cookie(), x.1)) =~= skel(s));
                },
            }
        }
        // The join's update keeps the cookie's name, so its position.
        lemma_find_name(skel(s), lit_cookie());
        match (cjoin(s), find_name(skel(s), lit_cookie())) {
            (Some(v), Some(k)) => lemma_find_name_update(skel(s), k, (lit_cookie(), v), lit_cookie()),
            _ => {},
        }
    }
}

/// One step of `build_headers`' passes over `s.take(i + 1)`: field `i` against the closed form over `s.take(i)`.
proof fn lemma_join_step(s: Fields, i: int)
    requires
        0 <= i < s.len(),
    ensures
        ({
            let (p, q, x) = (s.take(i), s.take(i + 1), s[i]);
            &&& fields_bytes(q) == fields_bytes(p) + x.0.len() + x.1.len()
            &&& ctotal(q) == ctotal(p) + if x.0 == lit_cookie() {
                x.1.len() + 2
            } else {
                0nat
            }
            &&& (find_name(skel(p), lit_cookie()) is Some) == (cjoin(p) is Some)
            &&& cjoin(p) is Some ==> cjoin(p)->0.len() + 2 == ctotal(p)
            &&& cjoin(p) is None ==> ctotal(p) == 0
            &&& is_pseudo(x.0) ==> skel(q) == skel(p) && cjoin(q) == cjoin(p)
            &&& !is_pseudo(x.0) && x.0 != lit_cookie() ==> skel(q) == skel(p).push(x) && cjoin(q) == cjoin(p)
                && find_name(skel(q), lit_cookie()) == find_name(skel(p), lit_cookie())
            &&& x.0 == lit_cookie() && cjoin(p) is None ==> skel(q) == skel(p).push(x) && cjoin(q) == Some(x.1)
                && find_name(skel(q), lit_cookie()) == Some(skel(p).len() as int)
            &&& x.0 == lit_cookie() && cjoin(p) is Some ==> skel(q) == skel(p) && cjoin(q) == Some(
                cjoin(p)->0 + lit_semi() + x.1,
            )
        }),
{
    let (p, q, x) = (s.take(i), s.take(i + 1), s[i]);
    assert(q.drop_last() =~= p);
    assert(q.last() == x);
    lemma_skel_cookie(p);
    lemma_cookie_not_pseudo();
    lemma_find_name_push(skel(p), x, lit_cookie());
}

/// The cost constant of `build_headers` (22 since Task 15: `out`'s slots are written by `CapVec::new` and the blank
/// ones dropped by `into_vec`'s cut, 2 per line; 24 since R8: each copied byte is zero-filled first, `merged`'s
/// `tot <= bytes + 2·lines` bytes too).
#[verifier::inline]
pub open spec fn c_bh() -> nat {
    24
}

/// The per-line cost constant of `cookie_scan`.
#[verifier::inline]
spec fn c_scan() -> nat {
    8
}

/// Pass 1 of `build_headers`: the merged cookie value's length, one name compare per line.
fn cookie_scan(fields: &[FieldLine]) -> (r: (usize, Ghost<nat>))
    requires
        fields_bytes(fields_view(fields@)) + 2 * fields@.len() <= usize::MAX,
    ensures
        r.0 == cookie_total(fields_view(fields@)),
        r.1@ <= c_scan() * fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let ghost mut work: nat = 1;
    proof {
        lemma_ctotal_le(fv);
    }
    let ck = x_cookie();
    let mut t: usize = 0;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            ck@ == lit_cookie(),
            ctotal(fv) <= usize::MAX,
            t == ctotal(fv.take(i as int)),
            work <= c_scan() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            lemma_join_step(fv, i as int);
            lemma_take_le(fv, i as int + 1);
            assert(fv[i as int] == fields@[i as int]@);
        }
        let (c, Ghost(ce)) = eq_bytes_w(fields[i].name.as_slice(), &ck);
        if c {
            t = t + fields[i].value.len() + 2;
        }
        i += 1;
        proof {
            work = work + 1 + ce;
        }
    }
    assert(fv.take(fields.len() as int) =~= fv);
    let r = if t >= 2 {
        t - 2
    } else {
        0
    };
    (r, Ghost(work))
}

/// Regular fields in order, with cookie lines merged. Pass 1 sizes the merged value; pass 2 copies each other field
/// into exact buffers and pushes every cookie value, "; "-joined, into one merged buffer of exactly that size, whose
/// line takes the first cookie's slot at the end.
fn build_headers(fields: &[FieldLine]) -> (r: (Vec<FieldLine>, Ghost<nat>))
    requires
        fields_bytes(fields_view(fields@)) + 2 * fields@.len() <= usize::MAX,
    ensures
        fields_view(r.0@) == request_headers(fields_view(fields@)),
        r.1@ <= c_bh() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let (tot, Ghost(w1)) = cookie_scan(fields);
    let mut out: CapVec<FieldLine> = CapVec::new(fields.len());
    let mut merged: CapVec<u8> = CapVec::new(tot);
    // The two allocations, `merged`'s `tot` zero-filled bytes (ruling R8), and `out`'s slots twice: each written by
    // `new`, each blank one dropped by `into_vec`'s cut.
    let ghost mut work: nat = w1 + 2 + tot as nat + 2 * fields@.len();
    proof {
        lemma_ctotal_le(fv);
    }
    let ck = x_cookie();
    let semi = x_semi();
    let mut first: Option<usize> = None;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            ck@ == lit_cookie(),
            semi@ == lit_semi(),
            tot == cookie_total(fv),
            out.wf(),
            out.cap() == fields.len(),
            merged.wf(),
            merged.cap() == tot,
            out@.len() <= i,
            out@.len() == skel(fv.take(i as int)).len(),
            first is None ==> cjoin(fv.take(i as int)) is None && merged@ == Seq::<u8>::empty(),
            first is None ==> forall|j: int|
                0 <= j < out@.len() ==> (#[trigger] out@[j])@ == skel(fv.take(i as int))[j],
            first matches Some(k) ==> k < out@.len() && find_name(skel(fv.take(i as int)), lit_cookie()) == Some(
                k as int,
            ) && cjoin(fv.take(i as int)) == Some(merged@),
            first matches Some(k) ==> forall|j: int|
                0 <= j < out@.len() && j != k ==> (#[trigger] out@[j])@ == skel(fv.take(i as int))[j],
            work <= w1 + 2 + tot + 2 * fields@.len() + 12 * i + 2 * fields_bytes(fv.take(i as int)),
        decreases fields.len() - i,
    {
        let f = &fields[i];
        let ghost p = fv.take(i as int);
        let ghost q = fv.take(i as int + 1);
        proof {
            lemma_join_step(fv, i as int);
            lemma_take_le(fv, i as int + 1);
            assert(fv[i as int] == f@);
        }
        let (c, Ghost(ce)) = eq_bytes_w(f.name.as_slice(), &ck);
        if is_pseudo_x(&f.name) {
            proof {
                work = work + 1 + ce;
            }
        } else if !c {
            let (l, Ghost(cl)) = copy_line(f);
            out.push(l);
            proof {
                work = work + 1 + ce + cl;
            }
        } else {
            let ghost mut cs: nat = 0;
            let ghost mut fst = false;
            match first {
                None => {
                    out.push(FieldLine { name: Vec::new(), value: Vec::new() });
                    first = Some(out.len() - 1);
                    proof {
                        fst = true;
                    }
                },
                Some(_) => {
                    let Ghost(c2) = merged.push_slice(&semi);
                    proof {
                        cs = c2;
                    }
                },
            }
            let Ghost(cv) = merged.push_slice(f.value.as_slice());
            proof {
                work = work + 1 + ce + cs + cv;
                if fst {
                    assert(merged@ =~= f.value@);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(fv.take(fields.len() as int) =~= fv);
        lemma_skel_cookie(fv);
        lemma_headers_join(fv);
    }
    match first {
        Some(k) => {
            // Exactly full: pass 1's T is the join's length.
            assert(merged@.len() == tot);
            let mut nm = CapVec::new(6);
            let Ghost(cn) = nm.push_slice(&ck);
            assert(nm@ =~= lit_cookie());
            let ghost old_out = out@;
            out.set(k, FieldLine { name: nm.into_vec(), value: merged.into_vec() });
            proof {
                // `nm`'s allocation, its 6 zero-filled bytes (ruling R8) and the copy
                work = work + 7 + cn;
                assert(fields_view(out@) =~= skel(fv).update(k as int, (lit_cookie(), cjoin(fv)->0)));
            }
        },
        None => {
            proof {
                assert(fields_view(out@) =~= skel(fv));
            }
        },
    }
    (out.into_vec(), Ghost(work))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//# A CONNECT request that does not conform
//# to these restrictions is malformed.
/// The error `connect_x` may return, `validate_request`'s requirement restated: H3_MESSAGE_ERROR when the CONNECT
/// request's `:authority` is absent or not authority-form (RFC 9114 §4.4, cited at `rfc_validate_request`: "A CONNECT
/// request that does not conform to these restrictions is malformed").
spec fn connect_allowed_err(a: Option<Seq<u8>>, c: u64) -> bool {
    c == H3_MESSAGE_ERROR && !(a matches Some(x) && authority_form(x))
}

/// `connect_allowed_err` is not vacuous: an authority-form `:authority` (`a:1`) is never refused, nor is any code but
/// H3_MESSAGE_ERROR; a CONNECT request with no `:authority` may be refused.
proof fn lemma_connect_allowed_err_rejects()
    ensures
        !connect_allowed_err(Some(seq![97u8, 58u8, 49u8]), H3_MESSAGE_ERROR),
        !connect_allowed_err(None, crate::codes::H3_FRAME_ERROR),
        connect_allowed_err(None, H3_MESSAGE_ERROR),
{
    let a = seq![97u8, 58u8, 49u8];
    assert(a.drop_last() =~= seq![97u8, 58u8]);
    reveal_with_fuel(trailing_digits, 2);
    assert(trailing_digits(a) == 1);
    lemma_uri_examples();
}

/// A CONNECT request's head: the `:authority` value in authority-form, copied.
fn connect_x(av: Option<&[u8]>) -> (r: (Result<RequestHead, u64>, Ghost<nat>))
    ensures
        match r.0 {
            Ok(h) => opt_view(av) matches Some(a) && authority_form(a) && h@ == SpecRequestHead::Connect {
                authority: a,
            },
            Err(c) => c == H3_MESSAGE_ERROR && !(opt_view(av) matches Some(a) && authority_form(a)),
        },
        r.0 matches Err(c) ==> connect_allowed_err(opt_view(av), c),
        r.1@ <= 5 * olen(opt_view(av)) + 4,
{
    match av {
        Some(auth) => {
            let (af, Ghost(wa)) = authority_form_x(auth);
            if af {
                let (a2, Ghost(wp)) = copy_bytes(auth);
                (Ok(RequestHead::Connect { authority: a2 }), Ghost(wa + wp))
            } else {
                (Err(H3_MESSAGE_ERROR), Ghost(wa))
            }
        },
        None => (Err(H3_MESSAGE_ERROR), Ghost(1)),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# This pseudo-header field MUST NOT be empty for "http" or "https"
//# URIs; "http" or "https" URIs that do not contain a path component
//# MUST include a value of / (ASCII 0x2f).
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# If the :scheme pseudo-header field identifies a scheme that has a
//# mandatory authority component (including "http" and "https"), the
//# request MUST contain either an :authority pseudo-header field or a
//# Host header field.  If these fields are present, they MUST NOT be
//# empty.  If both fields are present, they MUST contain the same value.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# A malformed request or response is one that is an otherwise valid
//# sequence of frames but is invalid due to:
//# *  the presence of prohibited fields or pseudo-header fields,
//# *  the absence of mandatory pseudo-header fields,
//# *  invalid values for pseudo-header fields,
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//# ":path":  Contains the path and query parts of the target URI (the
//# "path-absolute" production and optionally a ? character (ASCII
//# 0x3f) followed by the "query" production; see Sections 3.3 and 3.4
//# of [URI].
/// The error `request_x` may return, `validate_request`'s requirements restated: H3_MESSAGE_ERROR when `:method` is no
/// token, `:scheme` no scheme, `:path` neither a `/` path of `path_char`s nor an OPTIONS request's `*`, or the authority is not
/// acceptable (RFC 9114 §4.3.1, cited at `rfc_validate_request`, `rfc_path_ok` and `authority_ok`). Each is an invalid
/// value whatever the scheme (§4.1.2, "invalid values for pseudo-header fields"): `:path` is "path-absolute" and maybe
/// a query (RFC 3986 §3.3, §3.4: it starts with `/` and holds no byte outside `path_char`), a method is a `token` (RFC 9110 §9.1), a scheme is RFC 3986 §3.1's (`rfc_scheme`) and an
/// authority §3.2's (`rfc_authority`).
spec fn request_allowed_err(
    meth: Seq<u8>,
    scheme: Seq<u8>,
    path: Seq<u8>,
    a: Option<Seq<u8>>,
    h: Option<Seq<u8>>,
    c: u64,
) -> bool {
    c == H3_MESSAGE_ERROR && !(rfc_token(meth) && rfc_scheme(scheme) && rfc_path_ok(meth, path) && authority_ok(scheme, a, h))
}

/// Values both grammars take, by the automaton.
pub proof fn lemma_uri_examples()
    ensures
        rfc_scheme(lit_https()),
        rfc_authority(seq![97u8]),
        rfc_authority(seq![97u8, 58u8]),
        rfc_authority(seq![97u8, 58u8, 49u8]),
        rfc_authority(seq![91u8, 58u8, 58u8, 49u8, 93u8, 58u8, 49u8]),
{
    theorem_uri(lit_https());
    theorem_uri(seq![97u8]);
    theorem_uri(seq![97u8, 58u8]);
    theorem_uri(seq![97u8, 58u8, 49u8]);
    theorem_uri(seq![91u8, 58u8, 58u8, 49u8, 93u8, 58u8, 49u8]);
    assert(uri_scheme(uri_run(lit_https()))) by (compute);
    assert(uri_authority(uri_run(seq![97u8]))) by (compute);
    assert(uri_authority(uri_run(seq![97u8, 58u8]))) by (compute);
    assert(uri_authority(uri_run(seq![97u8, 58u8, 49u8]))) by (compute);
    assert(uri_authority(uri_run(seq![91u8, 58u8, 58u8, 49u8, 93u8, 58u8, 49u8]))) by (compute);
}

/// `request_allowed_err` is not vacuous: `GET https /` with `:authority` `a` is never refused, nor is any code but
/// H3_MESSAGE_ERROR; the same request with an empty `:path` may be refused. `a:` (an empty port) is never refused, `:1`
/// (an empty host) is, and so is every http or https request whose authority has an empty host. `OPTIONS *` is never
/// refused; every request with an invalid method or path is.
proof fn lemma_request_allowed_err_rejects()
    ensures
        !request_allowed_err(seq![71u8, 69u8, 84u8], lit_https(), seq![47u8], Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        !request_allowed_err(Seq::empty(), Seq::empty(), Seq::empty(), None, None, crate::codes::H3_FRAME_ERROR),
        request_allowed_err(seq![71u8, 69u8, 84u8], lit_https(), Seq::empty(), Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        !request_allowed_err(seq![71u8, 69u8, 84u8], lit_https(), seq![47u8], Some(seq![97u8, 58u8]), None, H3_MESSAGE_ERROR),
        request_allowed_err(seq![71u8, 69u8, 84u8], lit_https(), seq![47u8], Some(seq![58u8, 49u8]), None, H3_MESSAGE_ERROR),
        !request_allowed_err(lit_options(), lit_https(), seq![42u8], Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        // A space or a fragment in the path is refused; a path whose bytes are all `path_char`s (here `|`) is not.
        request_allowed_err(seq![71u8], lit_https(), seq![47u8, 32u8], Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        request_allowed_err(seq![71u8], lit_https(), seq![47u8, 35u8], Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        !request_allowed_err(seq![71u8], lit_https(), seq![47u8, 124u8], Some(seq![97u8]), None, H3_MESSAGE_ERROR),
        // RFC 9114 §4.1.2: a method that is no token, or a path that is neither `/..` nor an OPTIONS request's `*`, is
        // refused whatever the rest is.
        forall|m: Seq<u8>, s: Seq<u8>, p: Seq<u8>, a: Option<Seq<u8>>, h: Option<Seq<u8>>|
            !rfc_token(m) || !rfc_path_ok(m, p) ==> #[trigger] request_allowed_err(m, s, p, a, h, H3_MESSAGE_ERROR),
        // RFC 3986 §3.1, §3.2: a value that is no scheme or no authority is refused whatever the rest is; `[::1]:1` is never.
        forall|m: Seq<u8>, s: Seq<u8>, p: Seq<u8>, a: Option<Seq<u8>>, h: Option<Seq<u8>>|
            !rfc_scheme(s) ==> #[trigger] request_allowed_err(m, s, p, a, h, H3_MESSAGE_ERROR),
        forall|m: Seq<u8>, s: Seq<u8>, p: Seq<u8>, x: Seq<u8>, h: Option<Seq<u8>>|
            !rfc_authority(x) ==> #[trigger] request_allowed_err(m, s, p, Some(x), h, H3_MESSAGE_ERROR),
        !request_allowed_err(
            seq![71u8, 69u8, 84u8],
            lit_https(),
            seq![47u8],
            Some(seq![91u8, 58u8, 58u8, 49u8, 93u8, 58u8, 49u8]),
            None,
            H3_MESSAGE_ERROR,
        ),
        // RFC 9110 §4.2.1, §4.2.2: an http or https authority with an empty host is refused whatever the rest is.
        forall|m: Seq<u8>, s: Seq<u8>, p: Seq<u8>, x: Seq<u8>, h: Option<Seq<u8>>|
            http_scheme(s) && empty_host(x) ==> #[trigger] request_allowed_err(m, s, p, Some(x), h, H3_MESSAGE_ERROR),
        forall|m: Seq<u8>, s: Seq<u8>, p: Seq<u8>, y: Seq<u8>|
            http_scheme(s) && empty_host(y) ==> #[trigger] request_allowed_err(m, s, p, None, Some(y), H3_MESSAGE_ERROR),
{
    assert(eq_ci(lit_https(), lit_https()));
    assert(no_at(seq![97u8]));
    assert(no_at(seq![97u8, 58u8]));
    assert(no_at(seq![91u8, 58u8, 58u8, 49u8, 93u8, 58u8, 49u8]));
    lemma_uri_examples();
    lemma_token(seq![71u8, 69u8, 84u8]);
    lemma_token(seq![71u8]);
    lemma_token(lit_options());
    lemma_path_chars(seq![47u8]);
    lemma_path_chars(seq![47u8, 124u8]);
    assert(seq![47u8, 32u8][1] == 32u8);
    assert(seq![47u8, 35u8][1] == 35u8);
    lemma_path_chars(seq![47u8, 32u8]);
    lemma_path_chars(seq![47u8, 35u8]);
}

/// `rfc_token` with its cost: one unit per byte checked, and one.
fn token_x(v: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rfc_token(v@),
        r.1@ <= v@.len() + 1,
{
    proof {
        lemma_token(v@);
    }
    if v.len() == 0 {
        return (false, Ghost(1));
    }
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            work == i + 1,
            forall|k: int| 0 <= k < i ==> tchar_spec(#[trigger] v@[k]),
        decreases v.len() - i,
    {
        proof {
            // this iteration's unit, charged before any exit in it (sc-budget-unticked)
            work = work + 1;
        }
        if !tchar(v[i]) {
            proof {
                lemma_token(v@);
                assert(!tchar_spec(v@[i as int]));
                // this iteration's unit is in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid((i + 1) as nat, 1, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    (true, Ghost(work))
}

/// `rfc_path_ok` with its cost: a constant.
fn path_ok_x(meth: &[u8], path: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rfc_path_ok(meth@, path@),
        r.1@ <= path@.len() + 20,
{
    proof {
        lemma_path_chars(path@);
    }
    if path.len() > 0 && path[0] == 47 {
        let ghost mut work: nat = 1;
        let mut i = 0;
        while i < path.len()
            invariant
                i <= path.len(),
                work == i + 1,
                path@.len() > 0 && path@[0] == 47,
                path_chars(path@) == (forall|k: int| 0 <= k < path@.len() ==> path_char(#[trigger] path@[k])),
                forall|k: int| 0 <= k < i ==> path_char(#[trigger] path@[k]),
            decreases path.len() - i,
        {
            proof {
                // this iteration's unit, charged before any exit in it (sc-budget-unticked)
                work = work + 1;
            }
            if !path_char_x(path[i]) {
                proof {
                    assert(!path_char(path@[i as int]));
                    // this iteration's unit is in what the exit returns (sc-budget-unticked)
                    crate::frame::lemma_paid((i + 1) as nat, 1, work);
                }
                return (false, Ghost(work));
            }
            i += 1;
        }
        return (true, Ghost(work));
    }
    if path.len() == 1 && path[0] == 42 {
        let (o, Ghost(wo)) = eq_bytes_w(meth, &x_options());
        return (o, Ghost(wo + 8));
    }
    (false, Ghost(1))
}

/// A non-CONNECT request's head, given its method, scheme and path lines and the `:authority` and `host` values: the
/// checks, then the copies and `build_headers`.
fn request_x(fields: &[FieldLine], m: usize, sc: usize, pa: usize, av: Option<&[u8]>, hv: Option<&[u8]>) -> (r: (
    Result<RequestHead, u64>,
    Ghost<nat>,
))
    requires
        m < fields.len(),
        sc < fields.len(),
        pa < fields.len(),
        fields_bytes(fields_view(fields@)) + 32 * fields@.len() <= MAX_FIELD_SECTION_SIZE,
        olen(opt_view(av)) <= fields_bytes(fields_view(fields@)),
        olen(opt_view(hv)) <= fields_bytes(fields_view(fields@)),
    ensures
        ({
            let (meth, scheme, path) = (fields@[m as int].value@, fields@[sc as int].value@, fields@[pa as int].value@);
            let (a, h) = (opt_view(av), opt_view(hv));
            let ok = rfc_token(meth) && rfc_scheme(scheme) && rfc_path_ok(meth, path) && authority_ok(scheme, a, h);
            match r.0 {
                Ok(hd) => ok && hd@ == SpecRequestHead::Request(
                    SpecRequest {
                        method: meth,
                        scheme,
                        authority: request_authority(a, h),
                        path,
                        headers: request_headers(fields_view(fields@)),
                    },
                ),
                Err(c) => c == H3_MESSAGE_ERROR && !ok,
            }
        }),
        r.0 matches Err(c) ==> request_allowed_err(
            fields@[m as int].value@,
            fields@[sc as int].value@,
            fields@[pa as int].value@,
            opt_view(av),
            opt_view(hv),
            c,
        ),
        r.1@ <= 40 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1) + 20,
{
    hide(rfc_token);
    hide(rfc_path_ok);
    hide(authority_ok);
    let ghost fv = fields_view(fields@);
    proof {
        assert(fv[m as int] == fields@[m as int]@);
        assert(fv[sc as int] == fields@[sc as int]@);
        assert(fv[pa as int] == fields@[pa as int]@);
        lemma_fb_elem(fv, m as int);
        lemma_fb_elem(fv, sc as int);
        lemma_fb_elem(fv, pa as int);
    }
    let scheme = fields[sc].value.as_slice();
    let (tok, Ghost(wt)) = token_x(&fields[m].value);
    let (pok, Ghost(wp)) = path_ok_x(&fields[m].value, &fields[pa].value);
    let (sok, Ghost(ws)) = scheme_x(scheme);
    if !(tok && sok && pok) {
        return (Err(H3_MESSAGE_ERROR), Ghost(wt + wp + ws));
    }
    let (aok, Ghost(wa)) = authority_ok_x(scheme, av, hv);
    if !aok {
        return (Err(H3_MESSAGE_ERROR), Ghost(wt + wp + ws + wa));
    }
    let (headers, Ghost(wb)) = build_headers(fields);
    let (method, Ghost(c1)) = copy_bytes(&fields[m].value);
    let (sch, Ghost(c2)) = copy_bytes(scheme);
    let (authority, Ghost(c3)) = request_authority_x(av, hv);
    let (path, Ghost(c4)) = copy_bytes(&fields[pa].value);
    (
        Ok(RequestHead::Request(Request { method, scheme: sch, authority, path, headers })),
        Ghost(wt + wp + ws + wa + wb + c1 + c2 + c3 + c4),
    )
}

/// The cost constant of `validate_request`: `common_ok_x` (360), five `find_first`s with their literals (95), and
/// `request_x` (40 since R8: its copies zero-fill first; and 20), each per field byte, line and one; the CONNECT compare and `connect_x` fit in the rest.
#[verifier::inline]
pub open spec fn c_vr() -> nat {
    500
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# Endpoints MUST treat a request or response that contains
//# undefined or invalid pseudo-header fields as malformed.
/// Validate a decoded request header section. `Request.headers` holds the regular fields with
/// cookie lines merged.
pub fn validate_request(fields: &[FieldLine]) -> (r: (Result<RequestHead, u64>, Ghost<nat>))
    requires
        fields_bytes(fields_view(fields@)) + 32 * fields@.len() <= MAX_FIELD_SECTION_SIZE,
    ensures
        match r.0 {
            Ok(h) => rfc_validate_request(fields_view(fields@)) == Ok::<SpecRequestHead, u64>(h@),
            Err(c) => rfc_validate_request(fields_view(fields@)) == Err::<SpecRequestHead, u64>(c),
        },
        // RFC 9114 §4.1.2: the error of any request head whose section decodes to these fields.
        r.0 matches Err(c) ==> forall|q: Seq<u8>|
            rfc_decode_field_section_bounded(q, MAX_FIELD_SECTION_SIZE) == Ok::<Fields, BoundedError>(fields_view(fields@))
                ==> #[trigger] allowed_hdr_err(Phase::AwaitHeaders, q, ReqError::Stream(c)),
        r.1@ <= c_vr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let (ok, Ghost(w0)) = common_ok_x(fields);
    if !ok {
        return (Err(H3_MESSAGE_ERROR), Ghost(w0));
    }
    let (mi, Ghost(w1)) = find_first(fields, &x_method());
    let (si, Ghost(w2)) = find_first(fields, &x_scheme());
    let (ai, Ghost(w3)) = find_first(fields, &x_authority());
    let (pi, Ghost(w4)) = find_first(fields, &x_path());
    let (hi, Ghost(w5)) = find_first(fields, &x_host());
    let ghost work: nat = w0 + w1 + w2 + w3 + w4 + w5 + 33;
    let m = match mi {
        Some(m) => m,
        None => return (Err(H3_MESSAGE_ERROR), Ghost(work)),
    };
    let av = value_at(fields, ai);
    proof {
        assert(forall|k: int| 0 <= k < fields.len() ==> fv[k] == (#[trigger] fields@[k])@);
        if let Some(a) = ai {
            lemma_fb_elem(fv, a as int);
        }
    }
    let (isc, Ghost(wc)) = eq_bytes_w(&fields[m].value, &x_connect());
    if isc {
        if si.is_none() && pi.is_none() {
            let (r, Ghost(wn)) = connect_x(av);
            return (r, Ghost(work + wc + 7 + wn));
        }
        return (Err(H3_MESSAGE_ERROR), Ghost(work + wc + 7));
    }
    match (si, pi) {
        (Some(s), Some(p)) => {
            let hv = value_at(fields, hi);
            proof {
                if let Some(h) = hi {
                    lemma_fb_elem(fv, h as int);
                }
            }
            let (r, Ghost(wr)) = request_x(fields, m, s, p, av, hv);
            (r, Ghost(work + wc + 7 + wr))
        },
        _ => (Err(H3_MESSAGE_ERROR), Ghost(work + wc + 7)),
    }
}

/// The per-line cost constant of `validate_trailers`: `is_conn_specific_x_w` (125), the `te` literal and compare (5)
/// and the step, plus the name and value checks' bytes.
#[verifier::inline]
pub open spec fn c_tr() -> nat {
    134
}

pub fn validate_trailers(fields: &[FieldLine]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rfc_validate_trailers(fields_view(fields@)),
        r.1@ <= c_tr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost mut work: nat = 1;
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> !is_pseudo((#[trigger] fv[k]).0) && valid_field_name(fv[k].0)
                    && valid_field_value(fv[k].1) && !conn_specific(fv[k].0) && fv[k].0 != lit_te(),
            work <= c_tr() * (fields_bytes(fv.take(i as int)) + i) + 1,
        decreases fields.len() - i,
    {
        let ghost w_it: nat = work;
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        let (nm, Ghost(w1)) = field_name_ok_w(&f.name);
        let (vl, Ghost(w2)) = field_value_ok_w(&f.value);
        let (cs, Ghost(w3)) = is_conn_specific_x_w(&f.name);
        let (te, Ghost(w4)) = eq_bytes_w(&f.name, &x_te());
        proof {
            work = work + w1 + w2 + w3 + w4 + 3;
        }
        if is_pseudo_x(&f.name) || !nm || !vl || cs || te {
            proof {
                // the iteration's charges are in what the exit returns (sc-budget-unticked)
                crate::frame::lemma_paid(w_it, w1 + w2 + w3 + w4 + 3, work);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    (true, Ghost(work))
}

/// The first `content-length` value, when present and valid (`validate_request` rejects the
/// others).
pub fn content_length(fields: &[FieldLine]) -> (r: (Option<u64>, Ghost<nat>))
    ensures
        r.0 == rfc_content_length(fields_view(fields@)),
        r.1@ <= 20 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let (fi, Ghost(w1)) = find_first(fields, &x_content_length());
    match fi {
        Some(k) => {
            proof {
                assert(fields_view(fields@)[k as int] == fields@[k as int]@);
                lemma_fb_elem(fields_view(fields@), k as int);
            }
            let (pc, Ghost(w2)) = parse_cl_w(&fields[k].value);
            match pc {
                Some(x) => (Some(x), Ghost(w1 + w2 + 14)),
                None => (None, Ghost(w1 + w2 + 14)),
            }
        },
        None => (None, Ghost(w1 + 14)),
    }
}

fn resp_header_ok_x(f: &FieldLine) -> (r: bool)
    ensures
        r == resp_header_ok(f@),
{
    field_name_ok(&f.name) && !is_pseudo_x(&f.name) && field_value_ok(&f.value)
        && !is_conn_specific_x(&f.name) && !eq_bytes(&f.name, &x_te())
        && f.name.len() as u64 <= PREFIX_INT_MAX
        && f.value.len() as u64 <= PREFIX_INT_MAX
}

fn resp_cl_ok_x(f: &FieldLine, body_len: usize, status: u16, head: bool) -> (r: bool)
    ensures
        r == resp_cl_ok(f@, body_len as int, status, head),
{
    if !eq_bytes(&f.name, &x_content_length()) {
        return true;
    }
    if status == 204 {
        return false;
    }
    match parse_cl(&f.value) {
        Some(x) => head || status == 304 || x == body_len as u64,
        None => false,
    }
}

pub fn check_response(r: &Response, head: bool) -> (ok: bool)
    ensures
        ok == valid_response(r@, head),
{
    if r.status < 200 || r.status > 599 {
        return false;
    }
    if (head || r.status == 204 || r.status == 205 || r.status == 304) && r.body.len() > 0 {
        return false;
    }
    let mut i = 0;
    while i < r.headers.len()
        invariant
            i <= r.headers.len(),
            forall|k: int|
                0 <= k < i ==> resp_header_ok(#[trigger] r.headers@[k]@) && resp_cl_ok(
                    r.headers@[k]@,
                    r.body@.len() as int,
                    r.status,
                    head,
                ),
        decreases r.headers.len() - i,
    {
        if !resp_header_ok_x(&r.headers[i]) || !resp_cl_ok_x(&r.headers[i], r.body.len(), r.status, head) {
            proof {
                assert(r@.headers[i as int] == r.headers@[i as int]@);
                assert(!valid_response(r@, head)) by {
                    if valid_response(r@, head) {
                        assert(resp_header_ok(r@.headers[i as int]));
                        assert(resp_cl_ok(r@.headers[i as int], r@.body.len() as int, r@.status, head));
                    }
                }
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < r@.headers.len() implies resp_header_ok(
            #[trigger] r@.headers[k],
        ) && resp_cl_ok(r@.headers[k], r@.body.len() as int, r@.status, head) by {
            assert(r@.headers[k] == r.headers@[k]@);
        }
    }
    true
}

// =============================================================================
// The budget forms (FD-7): each fn above that returns a `Ghost<nat>` cost, with its cost taken from the budget.
// =============================================================================

/// `eq_bytes_w` on the Budget API.
pub fn eq_bytes_w_b(a: &[u8], b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_eq() * ((if a@.len() <= b@.len() {
            a@.len()
        } else {
            b@.len()
        }) + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == (a@ == b@),
        old(bud).n() - final(bud).n() <= c_eq() * ((if a@.len() <= b@.len() {
            a@.len()
        } else {
            b@.len()
        }) + 1),
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= a.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
            b0 == old(bud).n(),
            b0 >= a@.len() + 1,
            b0 - bud.n() == i + 1,
        decreases a.len() - i,
    {
        tick(Tracked(bud), 1);
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `field_name_ok_w` on the Budget API.
pub fn field_name_ok_w_b(n: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= n@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == valid_field_name(n@),
        old(bud).n() - final(bud).n() <= n@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if n.len() == 0 {
        return false;
    }
    let mut i = 0;
    while i < n.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= n.len(),
            forall|k: int| 0 <= k < i ==> tchar_lc_spec(#[trigger] n@[k]),
            b0 == old(bud).n(),
            b0 >= n@.len() + 1,
            b0 - bud.n() == i + 1,
        decreases n.len() - i,
    {
        tick(Tracked(bud), 1);
        if !tchar_lc(n[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `field_value_ok_w` on the Budget API.
pub fn field_value_ok_w_b(v: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= v@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == valid_field_value(v@),
        old(bud).n() - final(bud).n() <= v@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if v.len() == 0 {
        return true;
    }
    if !vchar(v[0]) || !vchar(v[v.len() - 1]) {
        return false;
    }
    let mut i = 0;
    while i < v.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> vchar_spec(#[trigger] v@[k]) || v@[k] == 32 || v@[k] == 9,
            b0 == old(bud).n(),
            b0 >= v@.len() + 1,
            b0 - bud.n() == i + 1,
        decreases v.len() - i,
    {
        tick(Tracked(bud), 1);
        if !(vchar(v[i]) || v[i] == 32 || v[i] == 9) {
            return false;
        }
        i += 1;
    }
    true
}

fn find_first_b(fields: &[FieldLine], lit: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        lit@.len() <= 17,
        old(bud).n() >= c_find() * fields@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        match r {
            Some(k) => k < fields.len() && find_name(fields_view(fields@), lit@) == Some(k as int),
            None => find_name(fields_view(fields@), lit@) == None::<int>,
        },
        old(bud).n() - final(bud).n() <= c_find() * fields@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    let mut r: Option<usize> = None;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            lit@.len() <= 17,
            match r {
                Some(k) => k < i && find_name(fields_view(fields@).take(i as int), lit@) == Some(
                    k as int,
                ),
                None => find_name(fields_view(fields@).take(i as int), lit@) == None::<int>,
            },
            b0 == old(bud).n(),
            b0 >= c_find() * fields@.len() + 1,
            b0 - bud.n() <= c_find() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            let t = fields_view(fields@).take(i as int + 1);
            assert(t.drop_last() =~= fields_view(fields@).take(i as int));
            assert(t.last() == fields@[i as int]@);
        }
        tick(Tracked(bud), 1);
        if r.is_none() {
            let e = eq_bytes_w_b(&fields[i].name, lit, Tracked(bud));
            if e {
                r = Some(i);
            }
        }
        i += 1;
    }
    assert(fields_view(fields@).take(fields.len() as int) =~= fields_view(fields@));
    r
}

fn count_x_b(fields: &[FieldLine], lit: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
    requires
        lit@.len() <= 17,
        old(bud).n() >= c_find() * fields@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == count_name(fields_view(fields@), lit@),
        old(bud).n() - final(bud).n() <= c_find() * fields@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    let mut c: usize = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            lit@.len() <= 17,
            c <= i,
            c == count_name(fields_view(fields@).take(i as int), lit@),
            b0 == old(bud).n(),
            b0 >= c_find() * fields@.len() + 1,
            b0 - bud.n() <= c_find() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            let t = fields_view(fields@).take(i as int + 1);
            assert(t.drop_last() =~= fields_view(fields@).take(i as int));
            assert(t.last() == fields@[i as int]@);
        }
        tick(Tracked(bud), 1);
        let e = eq_bytes_w_b(&fields[i].name, lit, Tracked(bud));
        if e {
            c += 1;
        }
        i += 1;
    }
    assert(fields_view(fields@).take(fields.len() as int) =~= fields_view(fields@));
    c
}

/// The four compares and their literals (29 bytes written).
fn is_request_pseudo_x_b(n: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 62,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == request_pseudo(n@),
        old(bud).n() - final(bud).n() <= 62,
{
    tick(Tracked(bud), 29);
    let a = eq_bytes_w_b(n, &x_method(), Tracked(bud));
    let b = eq_bytes_w_b(n, &x_scheme(), Tracked(bud));
    let c = eq_bytes_w_b(n, &x_authority(), Tracked(bud));
    let d = eq_bytes_w_b(n, &x_path(), Tracked(bud));
    a || b || c || d
}

fn is_conn_specific_x_w_b(n: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_conn(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == conn_specific(n@),
        old(bud).n() - final(bud).n() <= c_conn(),
{
    tick(Tracked(bud), 60);
    let a = eq_bytes_w_b(n, &x_connection(), Tracked(bud));
    let b = eq_bytes_w_b(n, &x_keep_alive(), Tracked(bud));
    let c = eq_bytes_w_b(n, &x_proxy_connection(), Tracked(bud));
    let d = eq_bytes_w_b(n, &x_transfer_encoding(), Tracked(bud));
    let e = eq_bytes_w_b(n, &x_upgrade(), Tracked(bud));
    a || b || c || d || e
}

fn syntax_ok_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_syn() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == fields_syntax_ok(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_syn() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> (request_pseudo((#[trigger] fv[k]).0) || valid_field_name(fv[k].0))
                    && valid_field_value(fv[k].1),
            b0 == old(bud).n(),
            b0 >= c_syn() * (fields_bytes(fv) + fields@.len() + 1),
            b0 - bud.n() <= c_syn() * (fields_bytes(fv.take(i as int)) + i) + 1,
        decreases fields.len() - i,
    {
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        tick(Tracked(bud), 1);
        let p = is_request_pseudo_x_b(&f.name, Tracked(bud));
        let nm = if p {
            p
        } else {
            field_name_ok_w_b(&f.name, Tracked(bud))
        };
        let vl = field_value_ok_w_b(&f.value, Tracked(bud));
        if !((p || nm) && vl) {
            return false;
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    true
}

fn pseudo_first_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= fields@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == pseudo_first(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut seen = false;
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            fv == fields_view(fields@),
            b0 == old(bud).n(),
            b0 >= fields@.len() + 1,
            b0 - bud.n() == i + 1,
            seen == exists|k: int| 0 <= k < i && !is_pseudo((#[trigger] fv[k]).0),
            forall|a: int, b: int|
                0 <= a < b < i && !is_pseudo((#[trigger] fv[a]).0) ==> !is_pseudo(
                    (#[trigger] fv[b]).0,
                ),
        decreases fields.len() - i,
    {
        tick(Tracked(bud), 1);
        proof {
            assert(fv[i as int] == fields@[i as int]@);
        }
        let p = is_pseudo_x(&fields[i].name);
        if p && seen {
            proof {
                let a = choose|k: int| 0 <= k < i && !is_pseudo((#[trigger] fv[k]).0);
                assert(!pseudo_first(fv)) by {
                    if pseudo_first(fv) {
                        assert(0 <= a < i as int && !is_pseudo(fv[a].0));
                    }
                }
            }
            return false;
        }
        if !p {
            seen = true;
        }
        i += 1;
    }
    true
}

fn pseudo_once_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_once() * (fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == pseudo_once(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_once() * (fields@.len() + 1),
{
    tick(Tracked(bud), 33);
    let a = count_x_b(fields, &x_method(), Tracked(bud));
    let b = count_x_b(fields, &x_scheme(), Tracked(bud));
    let c = count_x_b(fields, &x_authority(), Tracked(bud));
    let d = count_x_b(fields, &x_path(), Tracked(bud));
    let e = count_x_b(fields, &x_host(), Tracked(bud));
    a <= 1 && b <= 1 && c <= 1 && d <= 1 && e <= 1
}

fn no_conn_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_noconn() * fields@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == no_conn_fields(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_noconn() * fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> !conn_specific((#[trigger] fv[k]).0) && (fv[k].0 == lit_te()
                    ==> fv[k].1 == lit_trailers()),
            b0 == old(bud).n(),
            b0 >= c_noconn() * fields@.len() + 1,
            b0 - bud.n() <= c_noconn() * i + 1,
        decreases fields.len() - i,
    {
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
        }
        tick(Tracked(bud), 11);
        let cs = is_conn_specific_x_w_b(&f.name, Tracked(bud));
        let te = eq_bytes_w_b(&f.name, &x_te(), Tracked(bud));
        let tr = eq_bytes_w_b(&f.value, &x_trailers(), Tracked(bud));
        if cs || (te && !tr) {
            return false;
        }
        i += 1;
    }
    true
}

/// `parse_cl_w` on the Budget API.
fn parse_cl_w_b(v: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        old(bud).n() >= v@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        match r {
            Some(x) => cl_valid(v@) && x as int == digits_val(v@),
            None => !cl_valid(v@),
        },
        old(bud).n() - final(bud).n() <= v@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut acc: u64 = 0;
    let mut i = 0;
    while i < v.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= v.len(),
            b0 == old(bud).n(),
            b0 >= v@.len() + 1,
            b0 - bud.n() == i + 1,
            forall|k: int| 0 <= k < i ==> 48 <= #[trigger] v@[k] && v@[k] <= 57,
            acc as int == digits_val(v@.take(i as int)),
        decreases v.len() - i,
    {
        tick(Tracked(bud), 1);
        let b = v[i];
        if b < 48 || b > 57 {
            return None;
        }
        let d = (b - 48) as u64;
        proof {
            assert(v@.take(i as int + 1).drop_last() =~= v@.take(i as int));
        }
        if acc > (u64::MAX - d) / 10 {
            proof {
                assert(acc as int * 10 + d as int >= 0x1_0000_0000_0000_0000);
                lemma_digits_mono(v@, i as int + 1, v@.len() as int);
                assert(v@.take(v@.len() as int) =~= v@);
            }
            return None;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    assert(v@.take(v.len() as int) =~= v@);
    if v.len() == 0 {
        None
    } else {
        Some(acc)
    }
}

fn cl_ok_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_clok() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == cl_ok(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_clok() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    let first = find_first_b(fields, &x_content_length(), Tracked(bud));
    proof {
        lemma_find_name(fv, lit_content_length());
    }
    tick(Tracked(bud), 14);
    let k = match first {
        None => return true,
        Some(k) => k,
    };
    proof {
        assert(fv[k as int] == fields@[k as int]@);
    }
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            k < fields.len(),
            fv == fields_view(fields@),
            find_name(fv, lit_content_length()) == Some(k as int),
            lookup(fv, lit_content_length()) == Some(fv[k as int].1),
            forall|j: int|
                0 <= j < i && (#[trigger] fv[j]).0 == lit_content_length() ==> cl_valid(fv[j].1)
                    && fv[j].1 == fv[k as int].1,
            b0 == old(bud).n(),
            b0 >= c_clok() * (fields_bytes(fv) + fields@.len() + 1),
            b0 - bud.n() <= c_find() * fields.len() + 15 + 32 * i + 2 * fields_bytes(fv.take(i as int)),
        decreases fields.len() - i,
    {
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        tick(Tracked(bud), 15);
        let e = eq_bytes_w_b(&f.name, &x_content_length(), Tracked(bud));
        if e {
            let pc = parse_cl_w_b(&f.value, Tracked(bud));
            let ok = match pc {
                Some(_) => eq_bytes_w_b(&f.value, &fields[k].value, Tracked(bud)),
                None => false,
            };
            if !ok {
                return false;
            }
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    true
}

fn common_ok_x_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_common() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == common_ok(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_common() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let a = syntax_ok_x_b(fields, Tracked(bud));
    if !a {
        return false;
    }
    let b = pseudo_first_x_b(fields, Tracked(bud));
    if !b {
        return false;
    }
    let c = pseudo_once_x_b(fields, Tracked(bud));
    if !c {
        return false;
    }
    let d = no_conn_x_b(fields, Tracked(bud));
    if !d {
        return false;
    }
    cl_ok_x_b(fields, Tracked(bud))
}

fn eq_ci_x_b(s: &[u8], lit: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= (if s@.len() <= lit@.len() {
            s@.len()
        } else {
            lit@.len()
        }) + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == eq_ci(s@, lit@),
        old(bud).n() - final(bud).n() <= s@.len() + 1,
        old(bud).n() - final(bud).n() <= lit@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if s.len() != lit.len() {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= s.len(),
            s@.len() == lit@.len(),
            b0 == old(bud).n(),
            b0 >= s@.len() + 1,
            b0 - bud.n() == i + 1,
            forall|k: int|
                0 <= k < i ==> (if 65 <= #[trigger] s@[k] && s@[k] <= 90 {
                    (s@[k] + 32) as u8
                } else {
                    s@[k]
                }) == lit@[k],
        decreases s.len() - i,
    {
        tick(Tracked(bud), 1);
        let c = if 65 <= s[i] && s[i] <= 90 {
            s[i] + 32
        } else {
            s[i]
        };
        if c != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `is_http_scheme` on the Budget API.
pub fn is_http_scheme_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 20,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == http_scheme(s@),
        old(bud).n() - final(bud).n() <= 20,
{
    tick(Tracked(bud), 4);
    let a = eq_ci_x_b(s, &x_http(), Tracked(bud));
    if a {
        return true;
    }
    tick(Tracked(bud), 5);
    eq_ci_x_b(s, &x_https(), Tracked(bud))
}

fn no_at_x_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= s@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == no_at(s@),
        old(bud).n() - final(bud).n() <= s@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    while i < s.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= s.len(),
            b0 == old(bud).n(),
            b0 >= s@.len() + 1,
            b0 - bud.n() == i + 1,
            forall|k: int| 0 <= k < i ==> (#[trigger] s@[k]) != 64u8,
        decreases s.len() - i,
    {
        tick(Tracked(bud), 1);
        if s[i] == 64 {
            return false;
        }
        i += 1;
    }
    true
}

fn port_form_x_b(a: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 2 * a@.len() + 2,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == port_form(a@),
        old(bud).n() - final(bud).n() <= 2 * a@.len() + 2,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = a.len();
    while i > 0 && 48 <= a[i - 1] && a[i - 1] <= 57
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= a.len(),
            b0 == old(bud).n(),
            b0 >= 2 * a@.len() + 2,
            b0 - bud.n() == a.len() - i + 1,
            forall|k: int| i <= k < a.len() ==> is_digit(#[trigger] a@[k]),
        decreases i,
    {
        tick(Tracked(bud), 1);
        i -= 1;
    }
    proof {
        lemma_trailing_digits(a@, i as int);
    }
    if i < a.len() && i >= 2 && a[i - 1] == 58 {
        no_at_x_b(a, Tracked(bud))
    } else {
        false
    }
}

/// `uri_x` on the Budget API.
fn uri_x_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Uri)
    requires
        old(bud).n() >= s@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        uri_ok(r, s@),
        old(bud).n() - final(bud).n() == s@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut u = uri_new();
    let mut i = 0;
    assert(s@.take(0) =~= Seq::empty());
    while i < s.len()
        invariant
            i <= s.len(),
            b0 == old(bud).n(),
            b0 >= s@.len() + 1,
            b0 - bud.n() == i + 1,
            uri_ok(u, s@.take(i as int)),
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
        decreases s.len() - i,
    {
        tick(Tracked(bud), 1);
        proof {
            assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
        }
        uri_push(&mut u, s[i], Ghost(s@.take(i as int)));
        i += 1;
    }
    assert(s@.take(s@.len() as int) =~= s@);
    u
}

fn authority_x_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= s@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_authority(s@),
        old(bud).n() - final(bud).n() == s@.len() + 1,
{
    let u = uri_x_b(s, Tracked(bud));
    uri_is_authority(&u, Ghost(s@))
}

fn scheme_x_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= s@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_scheme(s@),
        old(bud).n() - final(bud).n() == s@.len() + 1,
{
    let u = uri_x_b(s, Tracked(bud));
    uri_is_scheme(&u, Ghost(s@))
}

fn authority_form_x_b(a: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 3 * a@.len() + 3,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == authority_form(a@),
        old(bud).n() - final(bud).n() <= 3 * a@.len() + 3,
{
    if port_form_x_b(a, Tracked(bud)) {
        authority_x_b(a, Tracked(bud))
    } else {
        false
    }
}

fn host_given_x_b(x: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 2 * x@.len() + 2,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == host_given(x@),
        old(bud).n() - final(bud).n() <= 2 * x@.len() + 2,
{
    if x.len() > 0 && x[0] != 58 {
        if no_at_x_b(x, Tracked(bud)) {
            authority_x_b(x, Tracked(bud))
        } else {
            false
        }
    } else {
        false
    }
}

fn authority_ok_x_b(scheme: &[u8], a: Option<&[u8]>, h: Option<&[u8]>, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= 3 * omax(a, h) + 26,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == authority_ok(scheme@, opt_view(a), opt_view(h)),
        old(bud).n() - final(bud).n() <= 3 * omax(a, h) + 26,
{
    hide(host_given);
    tick(Tracked(bud), 9);
    let e1 = eq_ci_x_b(scheme, &x_http(), Tracked(bud));
    let e2 = eq_ci_x_b(scheme, &x_https(), Tracked(bud));
    if !(e1 || e2) {
        return match a {
            Some(x) => authority_x_b(x, Tracked(bud)),
            None => true,
        };
    }
    match (a, h) {
        (None, None) => false,
        (Some(x), None) => host_given_x_b(x, Tracked(bud)),
        (None, Some(y)) => host_given_x_b(y, Tracked(bud)),
        (Some(x), Some(y)) => {
            let eq = eq_bytes_w_b(x, y, Tracked(bud));
            if eq {
                host_given_x_b(x, Tracked(bud))
            } else {
                false
            }
        },
    }
}

fn request_authority_x_b(a: Option<&[u8]>, h: Option<&[u8]>, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bud).n() >= 2 * (olen(opt_view(a)) + olen(opt_view(h))) + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + olen(opt_view(a)) + olen(opt_view(h)),
        r@ == request_authority(opt_view(a), opt_view(h)),
        old(bud).n() - final(bud).n() <= 2 * (olen(opt_view(a)) + olen(opt_view(h))) + 1,
{
    match a {
        Some(x) => copy_bytes_b(x, Tracked(bud)),
        None => match h {
            Some(y) => copy_bytes_b(y, Tracked(bud)),
            None => {
                tick(Tracked(bud), 1);
                Vec::new()
            },
        },
    }
}

/// `copy_line` on the Budget API.
fn copy_line_b(f: &FieldLine, Tracked(bud): Tracked<&mut Budget>) -> (r: FieldLine)
    requires
        old(bud).n() >= 2 * (f.name@.len() + f.value@.len()) + 2,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + f.name@.len() + f.value@.len(),
        r@ == f@,
        old(bud).n() - final(bud).n() == 2 * (f.name@.len() + f.value@.len()) + 2,
{
    proof {
        byteq::capvec::lemma_slot_bytes();
    }
    // the two allocations and their zero-fills (ruling R8), then the copies
    let mut n = CapVec::with_slots_b(f.name.len(), Tracked(bud));
    let Ghost(_cn) = n.push_slice_b(f.name.as_slice(), Tracked(bud));
    let mut v = CapVec::with_slots_b(f.value.len(), Tracked(bud));
    let Ghost(_cv) = v.push_slice_b(f.value.as_slice(), Tracked(bud));
    assert(n@ =~= f.name@);
    assert(v@ =~= f.value@);
    FieldLine { name: n.into_vec(), value: v.into_vec() }
}

fn cookie_scan_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
    requires
        fields_bytes(fields_view(fields@)) + 2 * fields@.len() <= usize::MAX,
        old(bud).n() >= c_scan() * fields@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == cookie_total(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_scan() * fields@.len() + 1,
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    proof {
        lemma_ctotal_le(fv);
    }
    let ck = x_cookie();
    let mut t: usize = 0;
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            fv == fields_view(fields@),
            ck@ == lit_cookie(),
            ctotal(fv) <= usize::MAX,
            t == ctotal(fv.take(i as int)),
            b0 == old(bud).n(),
            b0 >= c_scan() * fields@.len() + 1,
            b0 - bud.n() <= c_scan() * i + 1,
        decreases fields.len() - i,
    {
        proof {
            lemma_join_step(fv, i as int);
            lemma_take_le(fv, i as int + 1);
            assert(fv[i as int] == fields@[i as int]@);
        }
        tick(Tracked(bud), 1);
        let c = eq_bytes_w_b(fields[i].name.as_slice(), &ck, Tracked(bud));
        if c {
            t = t + fields[i].value.len() + 2;
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    if t >= 2 {
        t - 2
    } else {
        0
    }
}

/// `build_headers` on the Budget API.
pub fn build_headers_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<FieldLine>)
    requires
        fields_bytes(fields_view(fields@)) + 2 * fields@.len() <= usize::MAX,
        old(bud).n() >= c_bh() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() ==> final(bud).asked() <= old(bud).asked() + 2 * fields_bytes(fields_view(fields@)) + 50 * fields@.len() + 6,
        fields_view(r@) == request_headers(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_bh() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    proof {
        lemma_ctotal_le(fv);
    }
    let tot = cookie_scan_b(fields, Tracked(bud));
    let ghost w1 = b0 - bud.n();
    // The two allocations, `merged`'s `tot` zero-filled bytes (ruling R8), and `out`'s slots twice: each written by
    // `new`, each blank one dropped by `into_vec`'s cut.
    let ghost ask0 = *bud;
    tick(Tracked(bud), 1);
    if fields.len() > 0 {
        tick(Tracked(bud), 2 * fields.len() as u64);
    }
    let mut out: CapVec<FieldLine> = CapVec::new(fields.len());
    proof {
        lemma_ask_sizes();
        Budget::ask_slots(bud, ask0, fields.len() as nat, slot_bytes::<FieldLine>());
        crate::qpack::field_section::lemma_line_slots(fields@.len());
    }
    let mut merged: CapVec<u8> = CapVec::with_slots_b(tot, Tracked(bud));
    let ck = x_cookie();
    let semi = x_semi();
    let mut first: Option<usize> = None;
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> bud.asked() <= old(bud).asked() + 48 * fields@.len() + tot + fields_bytes(fv.take(i as int)),
            i <= fields.len(),
            fv == fields_view(fields@),
            ck@ == lit_cookie(),
            semi@ == lit_semi(),
            tot == cookie_total(fv),
            out.wf(),
            out.cap() == fields.len(),
            merged.wf(),
            merged.cap() == tot,
            out@.len() <= i,
            out@.len() == skel(fv.take(i as int)).len(),
            first is None ==> cjoin(fv.take(i as int)) is None && merged@ == Seq::<u8>::empty(),
            first is None ==> forall|j: int|
                0 <= j < out@.len() ==> (#[trigger] out@[j])@ == skel(fv.take(i as int))[j],
            first matches Some(k) ==> k < out@.len() && find_name(skel(fv.take(i as int)), lit_cookie()) == Some(
                k as int,
            ) && cjoin(fv.take(i as int)) == Some(merged@),
            first matches Some(k) ==> forall|j: int|
                0 <= j < out@.len() && j != k ==> (#[trigger] out@[j])@ == skel(fv.take(i as int))[j],
            b0 == old(bud).n(),
            b0 >= c_bh() * (fields_bytes(fv) + fields@.len() + 1),
            tot <= fields_bytes(fv) + 2 * fields@.len(),
            w1 <= c_scan() * fields@.len() + 1,
            b0 - bud.n() <= w1 + 2 + tot + 2 * fields@.len() + 12 * i + 2 * fields_bytes(fv.take(i as int)),
        decreases fields.len() - i,
    {
        let f = &fields[i];
        let ghost p = fv.take(i as int);
        let ghost q = fv.take(i as int + 1);
        proof {
            lemma_join_step(fv, i as int);
            lemma_take_le(fv, i as int + 1);
            lemma_fb_take(fv, i as int);
            assert(fv[i as int] == f@);
        }
        tick(Tracked(bud), 1);
        let c = eq_bytes_w_b(f.name.as_slice(), &ck, Tracked(bud));
        if is_pseudo_x(&f.name) {
        } else if !c {
            let l = copy_line_b(f, Tracked(bud));
            out.push(l);
        } else {
            let ghost fst = first is None;
            match first {
                None => {
                    out.push(FieldLine { name: Vec::new(), value: Vec::new() });
                    first = Some(out.len() - 1);
                },
                Some(_) => {
                    let Ghost(_c2) = merged.push_slice_b(&semi, Tracked(bud));
                },
            }
            let Ghost(_cv) = merged.push_slice_b(f.value.as_slice(), Tracked(bud));
            proof {
                if fst {
                    assert(merged@ =~= f.value@);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(fv.take(fields.len() as int) =~= fv);
        lemma_skel_cookie(fv);
        lemma_headers_join(fv);
    }
    match first {
        Some(k) => {
            // Exactly full: pass 1's T is the join's length.
            assert(merged@.len() == tot);
            // `nm`'s allocation, its 6 zero-filled bytes (ruling R8) and the copy
            let mut nm = CapVec::with_slots_b(6, Tracked(bud));
            let Ghost(_cn) = nm.push_slice_b(&ck, Tracked(bud));
            assert(nm@ =~= lit_cookie());
            let ghost old_out = out@;
            out.set(k, FieldLine { name: nm.into_vec(), value: merged.into_vec() });
            proof {
                assert(fields_view(out@) =~= skel(fv).update(k as int, (lit_cookie(), cjoin(fv)->0)));
            }
        },
        None => {
            proof {
                assert(fields_view(out@) =~= skel(fv));
            }
        },
    }
    out.into_vec()
}

/// `connect_x` on the Budget API.
fn connect_x_b(av: Option<&[u8]>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<RequestHead, u64>)
    requires
        old(bud).n() >= 5 * olen(opt_view(av)) + 4,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked() + olen(opt_view(av)),
        match r {
            Ok(h) => opt_view(av) matches Some(a) && authority_form(a) && h@ == SpecRequestHead::Connect {
                authority: a,
            },
            Err(c) => c == H3_MESSAGE_ERROR && !(opt_view(av) matches Some(a) && authority_form(a)),
        },
        r matches Err(c) ==> connect_allowed_err(opt_view(av), c),
        old(bud).n() - final(bud).n() <= 5 * olen(opt_view(av)) + 4,
{
    match av {
        Some(auth) => {
            let af = authority_form_x_b(auth, Tracked(bud));
            if af {
                let a2 = copy_bytes_b(auth, Tracked(bud));
                Ok(RequestHead::Connect { authority: a2 })
            } else {
                Err(H3_MESSAGE_ERROR)
            }
        },
        None => {
            tick(Tracked(bud), 1);
            Err(H3_MESSAGE_ERROR)
        },
    }
}

/// `token_x` on the Budget API.
fn token_x_b(v: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= v@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_token(v@),
        old(bud).n() - final(bud).n() <= v@.len() + 1,
{
    let ghost b0 = bud.n();
    proof {
        lemma_token(v@);
    }
    tick(Tracked(bud), 1);
    if v.len() == 0 {
        return false;
    }
    let mut i = 0;
    while i < v.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= v.len(),
            b0 == old(bud).n(),
            b0 >= v@.len() + 1,
            b0 - bud.n() == i + 1,
            forall|k: int| 0 <= k < i ==> tchar_spec(#[trigger] v@[k]),
        decreases v.len() - i,
    {
        tick(Tracked(bud), 1);
        if !tchar(v[i]) {
            proof {
                lemma_token(v@);
                assert(!tchar_spec(v@[i as int]));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// `path_ok_x` on the Budget API.
fn path_ok_x_b(meth: &[u8], path: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= path@.len() + 20,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_path_ok(meth@, path@),
        old(bud).n() - final(bud).n() <= path@.len() + 20,
{
    proof {
        lemma_path_chars(path@);
    }
    tick(Tracked(bud), 1);
    if path.len() > 0 && path[0] == 47 {
        let ghost b0 = bud.n();
        let mut i = 0;
        while i < path.len()
            invariant
                owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
                bud.asked() <= old(bud).asked(),
                i <= path.len(),
                b0 >= path@.len() + 19,
                b0 - bud.n() == i,
                old(bud).n() - b0 == 1,
                path@.len() > 0 && path@[0] == 47,
                path_chars(path@) == (forall|k: int| 0 <= k < path@.len() ==> path_char(#[trigger] path@[k])),
                forall|k: int| 0 <= k < i ==> path_char(#[trigger] path@[k]),
            decreases path.len() - i,
        {
            tick(Tracked(bud), 1);
            if !path_char_x(path[i]) {
                proof {
                    assert(!path_char(path@[i as int]));
                }
                return false;
            }
            i += 1;
        }
        return true;
    }
    if path.len() == 1 && path[0] == 42 {
        // the literal's 7 bytes
        tick(Tracked(bud), 7);
        return eq_bytes_w_b(meth, &x_options(), Tracked(bud));
    }
    false
}

/// `request_x` on the Budget API.
fn request_x_b(
    fields: &[FieldLine],
    m: usize,
    sc: usize,
    pa: usize,
    av: Option<&[u8]>,
    hv: Option<&[u8]>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<RequestHead, u64>)
    requires
        m < fields.len(),
        sc < fields.len(),
        pa < fields.len(),
        fields_bytes(fields_view(fields@)) + 32 * fields@.len() <= MAX_FIELD_SECTION_SIZE,
        olen(opt_view(av)) <= fields_bytes(fields_view(fields@)),
        olen(opt_view(hv)) <= fields_bytes(fields_view(fields@)),
        old(bud).n() >= 40 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1) + 20,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() ==> final(bud).asked() <= old(bud).asked() + 7 * fields_bytes(fields_view(fields@)) + 50 * fields@.len() + 6,
        ({
            let (meth, scheme, path) = (fields@[m as int].value@, fields@[sc as int].value@, fields@[pa as int].value@);
            let (a, h) = (opt_view(av), opt_view(hv));
            let ok = rfc_token(meth) && rfc_scheme(scheme) && rfc_path_ok(meth, path) && authority_ok(scheme, a, h);
            match r {
                Ok(hd) => ok && hd@ == SpecRequestHead::Request(
                    SpecRequest {
                        method: meth,
                        scheme,
                        authority: request_authority(a, h),
                        path,
                        headers: request_headers(fields_view(fields@)),
                    },
                ),
                Err(c) => c == H3_MESSAGE_ERROR && !ok,
            }
        }),
        r matches Err(c) ==> request_allowed_err(
            fields@[m as int].value@,
            fields@[sc as int].value@,
            fields@[pa as int].value@,
            opt_view(av),
            opt_view(hv),
            c,
        ),
        old(bud).n() - final(bud).n() <= 40 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1) + 20,
{
    hide(rfc_token);
    hide(rfc_path_ok);
    hide(authority_ok);
    let ghost fv = fields_view(fields@);
    proof {
        assert(fv[m as int] == fields@[m as int]@);
        assert(fv[sc as int] == fields@[sc as int]@);
        assert(fv[pa as int] == fields@[pa as int]@);
        lemma_fb_elem(fv, m as int);
        lemma_fb_elem(fv, sc as int);
        lemma_fb_elem(fv, pa as int);
    }
    let scheme = fields[sc].value.as_slice();
    let tok = token_x_b(&fields[m].value, Tracked(bud));
    let pok = path_ok_x_b(&fields[m].value, &fields[pa].value, Tracked(bud));
    let sok = scheme_x_b(scheme, Tracked(bud));
    if !(tok && sok && pok) {
        return Err(H3_MESSAGE_ERROR);
    }
    let aok = authority_ok_x_b(scheme, av, hv, Tracked(bud));
    if !aok {
        return Err(H3_MESSAGE_ERROR);
    }
    let headers = build_headers_b(fields, Tracked(bud));
    let method = copy_bytes_b(&fields[m].value, Tracked(bud));
    let sch = copy_bytes_b(scheme, Tracked(bud));
    let authority = request_authority_x_b(av, hv, Tracked(bud));
    let path = copy_bytes_b(&fields[pa].value, Tracked(bud));
    Ok(RequestHead::Request(Request { method, scheme: sch, authority, path, headers }))
}

/// `validate_request` on the Budget API.
pub fn validate_request_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<RequestHead, u64>)
    requires
        fields_bytes(fields_view(fields@)) + 32 * fields@.len() <= MAX_FIELD_SECTION_SIZE,
        old(bud).n() >= c_vr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() ==> final(bud).asked() <= old(bud).asked() + 7 * fields_bytes(fields_view(fields@)) + 50 * fields@.len() + 6,
        match r {
            Ok(h) => rfc_validate_request(fields_view(fields@)) == Ok::<SpecRequestHead, u64>(h@),
            Err(c) => rfc_validate_request(fields_view(fields@)) == Err::<SpecRequestHead, u64>(c),
        },
        // RFC 9114 §4.1.2: the error of any request head whose section decodes to these fields.
        r matches Err(c) ==> forall|q: Seq<u8>|
            rfc_decode_field_section_bounded(q, MAX_FIELD_SECTION_SIZE) == Ok::<Fields, BoundedError>(fields_view(fields@))
                ==> #[trigger] allowed_hdr_err(Phase::AwaitHeaders, q, ReqError::Stream(c)),
        old(bud).n() - final(bud).n() <= c_vr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ok = common_ok_x_b(fields, Tracked(bud));
    if !ok {
        return Err(H3_MESSAGE_ERROR);
    }
    tick(Tracked(bud), 33);
    let mi = find_first_b(fields, &x_method(), Tracked(bud));
    let si = find_first_b(fields, &x_scheme(), Tracked(bud));
    let ai = find_first_b(fields, &x_authority(), Tracked(bud));
    let pi = find_first_b(fields, &x_path(), Tracked(bud));
    let hi = find_first_b(fields, &x_host(), Tracked(bud));
    let m = match mi {
        Some(m) => m,
        None => return Err(H3_MESSAGE_ERROR),
    };
    let av = value_at(fields, ai);
    proof {
        assert(forall|k: int| 0 <= k < fields.len() ==> fv[k] == (#[trigger] fields@[k])@);
        if let Some(a) = ai {
            lemma_fb_elem(fv, a as int);
        }
    }
    tick(Tracked(bud), 7);
    let isc = eq_bytes_w_b(&fields[m].value, &x_connect(), Tracked(bud));
    if isc {
        if si.is_none() && pi.is_none() {
            return connect_x_b(av, Tracked(bud));
        }
        return Err(H3_MESSAGE_ERROR);
    }
    match (si, pi) {
        (Some(s), Some(p)) => {
            let hv = value_at(fields, hi);
            proof {
                if let Some(h) = hi {
                    lemma_fb_elem(fv, h as int);
                }
            }
            request_x_b(fields, m, s, p, av, hv, Tracked(bud))
        },
        _ => Err(H3_MESSAGE_ERROR),
    }
}

/// `validate_trailers` on the Budget API.
pub fn validate_trailers_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_tr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_validate_trailers(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= c_tr() * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let ghost fv = fields_view(fields@);
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    let mut i = 0;
    while i < fields.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= fields.len(),
            fv == fields_view(fields@),
            forall|k: int|
                0 <= k < i ==> !is_pseudo((#[trigger] fv[k]).0) && valid_field_name(fv[k].0)
                    && valid_field_value(fv[k].1) && !conn_specific(fv[k].0) && fv[k].0 != lit_te(),
            b0 == old(bud).n(),
            b0 >= c_tr() * (fields_bytes(fv) + fields@.len() + 1),
            b0 - bud.n() <= c_tr() * (fields_bytes(fv.take(i as int)) + i) + 1,
        decreases fields.len() - i,
    {
        let f = &fields[i];
        proof {
            assert(fv[i as int] == fields@[i as int]@);
            lemma_fb_take(fv, i as int);
        }
        tick(Tracked(bud), 3);
        let nm = field_name_ok_w_b(&f.name, Tracked(bud));
        let vl = field_value_ok_w_b(&f.value, Tracked(bud));
        let cs = is_conn_specific_x_w_b(&f.name, Tracked(bud));
        let te = eq_bytes_w_b(&f.name, &x_te(), Tracked(bud));
        if is_pseudo_x(&f.name) || !nm || !vl || cs || te {
            return false;
        }
        i += 1;
    }
    assert(fv.take(fields.len() as int) =~= fv);
    true
}

/// `content_length` on the Budget API.
pub fn content_length_b(fields: &[FieldLine], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        old(bud).n() >= 20 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == rfc_content_length(fields_view(fields@)),
        old(bud).n() - final(bud).n() <= 20 * (fields_bytes(fields_view(fields@)) + fields@.len() + 1),
{
    let fi = find_first_b(fields, &x_content_length(), Tracked(bud));
    tick(Tracked(bud), 14);
    match fi {
        Some(k) => {
            proof {
                assert(fields_view(fields@)[k as int] == fields@[k as int]@);
                lemma_fb_elem(fields_view(fields@), k as int);
            }
            parse_cl_w_b(&fields[k].value, Tracked(bud))
        },
        None => None,
    }
}

/// `resp_header_ok_x` on the Budget API: the four checks, always all run.
fn resp_header_ok_x_b(f: &FieldLine, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= f.name@.len() + f.value@.len() + 130,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == resp_header_ok(f@),
        old(bud).n() - final(bud).n() <= f.name@.len() + f.value@.len() + 130,
{
    let nm = field_name_ok_w_b(&f.name, Tracked(bud));
    let vl = field_value_ok_w_b(&f.value, Tracked(bud));
    let cs = is_conn_specific_x_w_b(&f.name, Tracked(bud));
    let te = eq_bytes_w_b(&f.name, &x_te(), Tracked(bud));
    nm && !is_pseudo_x(&f.name) && vl && !cs && !te && f.name.len() as u64 <= PREFIX_INT_MAX
        && f.value.len() as u64 <= PREFIX_INT_MAX
}

/// `resp_cl_ok_x` on the Budget API.
fn resp_cl_ok_x_b(f: &FieldLine, body_len: usize, status: u16, head: bool, fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r:
    bool)
    requires
        old(bud).n() >= f.value@.len() + 16,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == resp_cl_ok_f(f@, body_len as int, status, head, fin),
        old(bud).n() - final(bud).n() <= f.value@.len() + 16,
{
    if !eq_bytes_w_b(&f.name, &x_content_length(), Tracked(bud)) {
        return true;
    }
    if status == 204 {
        return false;
    }
    match parse_cl_w_b(&f.value, Tracked(bud)) {
        Some(x) => head || status == 304 || !fin || x == body_len as u64,
        None => false,
    }
}

/// `check_response` on the Budget API: at most ten ticks per byte of the headers' size (name + value + 32 per line).
pub fn check_response_b(r: &Response, head: bool, fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
    requires
        old(bud).n() >= 10 * lines_size(fields_view(r.headers@)) + 2,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        ok == valid_response_f(r@, head, fin),
        old(bud).n() - final(bud).n() <= 10 * lines_size(fields_view(r.headers@)) + 2,
{
    let ghost b0 = bud.n();
    let ghost fv = fields_view(r.headers@);
    proof {
        lemma_ls_nonneg(fv);
    }
    tick(Tracked(bud), 1);
    if r.status < 200 || r.status > 599 {
        return false;
    }
    if (head || r.status == 204 || r.status == 205 || r.status == 304) && r.body.len() > 0 {
        return false;
    }
    proof {
        assert(fv.take(0) =~= Fields::empty());
        assert(lines_size(Fields::empty()) == 0);
    }
    let mut i = 0;
    while i < r.headers.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= r.headers.len(),
            fv == fields_view(r.headers@),
            forall|k: int|
                0 <= k < i ==> resp_header_ok(#[trigger] r.headers@[k]@) && resp_cl_ok_f(
                    r.headers@[k]@,
                    r.body@.len() as int,
                    r.status,
                    head,
                    fin,
                ),
            b0 == old(bud).n(),
            b0 >= 10 * lines_size(fv) + 2,
            b0 - bud.n() <= 1 + 10 * lines_size(fv.take(i as int)),
        decreases r.headers.len() - i,
    {
        let f = &r.headers[i];
        proof {
            assert(fv.len() == r.headers@.len());
            assert(fv[i as int] == f@);
            assert(fv.take(i as int + 1).drop_last() =~= fv.take(i as int));
            assert(fv.take(i as int + 1).last() == f@);
            lemma_ls_take(fv, i as int + 1);
        }
        tick(Tracked(bud), 1);
        let a = resp_header_ok_x_b(f, Tracked(bud));
        let c = resp_cl_ok_x_b(f, r.body.len(), r.status, head, fin, Tracked(bud));
        if !a || !c {
            proof {
                assert(r@.headers[i as int] == r.headers@[i as int]@);
                assert(!valid_response_f(r@, head, fin)) by {
                    if valid_response_f(r@, head, fin) {
                        assert(resp_header_ok(r@.headers[i as int]));
                        assert(resp_cl_ok_f(r@.headers[i as int], r@.body.len() as int, r@.status, head, fin));
                    }
                }
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(fv.len() == r.headers@.len());
        assert(fv.take(r.headers@.len() as int) =~= fv);
        assert forall|k: int| 0 <= k < r@.headers.len() implies resp_header_ok(#[trigger] r@.headers[k])
            && resp_cl_ok_f(r@.headers[k], r@.body.len() as int, r@.status, head, fin) by {
            assert(r@.headers[k] == r.headers@[k]@);
        }
    }
    true
}

} // verus!
