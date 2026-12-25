//! A request head held as its decoded field section (F-H3 H3-2, ruling R1): `SecRequest` keeps the `Section`, the
//! validation fold's line positions (`req_fold::ValX`) and an index of the merged header list (`ReqIndex`, built one
//! line at a time while the section decodes), so delivering it is a move and the application reads it in O(1) per
//! item without any string being copied. Its view is the `SpecRequest` `rfc_validate_request` computes over the
//! section's lines, the cookie merge (`request_headers`) included. `SecTrailers` holds a trailer section the same way.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, sized};
use crate::message::*;
use crate::qpack::section::*;
use crate::req_fold::*;
// Spec-only uses, erased by a plain `cargo build`.
#[allow(unused_imports)]
use crate::req_machine::*;
use byteq::budget::{tick, Budget};
use byteq::chunks::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// The merged-header index
// =============================================================================

/// A line's index in its section (`MAX_LINES` fits 16 bits): its own `CapVec` slot, plain data.
#[derive(Clone, Copy)]
pub struct Ix {
    pub v: u16,
}

impl byteq::capvec::Elem for Ix {
    type S = Ix;

    open spec fn get(s: Ix) -> Option<Ix> {
        Some(s)
    }

    open spec fn vacant(s: Ix) -> bool {
        true
    }

    fn blank() -> (s: Ix) {
        Ix { v: 0 }
    }

    proof fn lemma_cloned(a: Ix, b: Ix) {
    }

    fn put(x: Ix) -> (s: Ix) {
        x
    }

    fn peek(s: &Ix) -> (r: &Ix) {
        s
    }

    fn take(s: &mut Ix) -> (r: Ix) {
        *s
    }
}

impl byteq::capvec::Plain for Ix {
    proof fn lemma_get(s: Ix) {
    }
}

/// The requested bytes of one `Ix` (`tests/head.rs` checks it).
pub const IX_BYTES: usize = 2;

/// The `"; "`-join of `vs` (RFC 9114 §4.2.1's cookie merge).
pub open spec fn join_semi(vs: Seq<Seq<u8>>) -> Seq<u8>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Seq::empty()
    } else if vs.len() == 1 {
        vs[0]
    } else {
        join_semi(vs.drop_last()) + lit_semi() + vs.last()
    }
}

/// The values of lines `cks` of `f`.
pub open spec fn cvals(f: Fields, cks: Seq<Ix>) -> Seq<Seq<u8>> {
    Seq::new(cks.len(), |k: int| f[cks[k].v as int].1)
}

/// `hdr` names the lines of `regular_first_cookie(f)` and `cks` every cookie line of `f`, in order.
pub open spec fn idx_ok(f: Fields, hdr: Seq<Ix>, cks: Seq<Ix>) -> bool {
    let r = regular_first_cookie(f);
    &&& hdr.len() == r.len()
    &&& forall|i: int| 0 <= i < hdr.len() ==> (#[trigger] hdr[i]).v < f.len() && r[i] == f[hdr[i].v as int]
    &&& forall|k: int| 0 <= k < cks.len() ==> (#[trigger] cks[k]).v < f.len()
    &&& hdr.len() <= f.len()
    &&& cks.len() <= f.len()
    &&& cookie_join(f) == join_semi(cvals(f, cks))
    &&& (find_name(f, lit_cookie()) is Some) == (cks.len() > 0)
    &&& (find_name(r, lit_cookie()) is Some) == (cks.len() > 0)
}

/// The requested bytes of `n` indices in `Chunks`.
pub open spec fn ix_bytes(n: nat) -> nat {
    if n == 0 {
        0
    } else {
        (MAX_CHUNKS * CHUNKS_SLOT_BYTES + ((n + CHUNK - 1) / (CHUNK as int)) * CHUNK * IX_BYTES) as nat
    }
}

/// An index's most requested bytes (6,144).
pub open spec fn index_bytes_max() -> nat {
    2 * (MAX_CHUNKS * CHUNKS_SLOT_BYTES + MAX_CHUNKS * CHUNK * IX_BYTES) as nat
}

/// What an index takes whatever its lines: both outer lists and an unused part of a chunk each.
pub open spec fn index_own_max() -> nat {
    2 * (MAX_CHUNKS * CHUNKS_SLOT_BYTES + (CHUNK - 1) * IX_BYTES) as nat
}

/// A decoded head's most requested bytes (38,663), its section and its index: a line's two indices fit what its 32
/// bytes leave (`LINE_SPARE`).
pub open spec fn head_bytes_max() -> nat {
    section_bytes_max() + index_own_max()
}

/// Dropping an index: each list's free, its slots, a free per chunk.
pub open spec fn c_index_drop() -> nat {
    2 * (1 + 2 * MAX_CHUNKS) as nat
}

/// The merged-list index of a header or trailer section being decoded.
pub struct ReqIndex {
    hdr: Chunks<Ix>,
    cks: Chunks<Ix>,
}

proof fn lemma_ix_bytes(n: nat)
    requires
        n <= MAX_LINES,
    ensures
        ix_bytes(n) <= (MAX_CHUNKS * CHUNKS_SLOT_BYTES + MAX_CHUNKS * CHUNK * IX_BYTES) as nat,
        ix_bytes(n) <= MAX_CHUNKS * CHUNKS_SLOT_BYTES + (n + CHUNK - 1) * IX_BYTES,
{
    let k = n + CHUNK - 1;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, CHUNK as int);
    assert((k / 32) * 32 * 2 <= k * 2) by (nonlinear_arith)
        requires
            32 * (k / 32) <= k,
    ;
    if n > 0 {
        let c = CHUNK as int;
        vstd::arithmetic::div_mod::lemma_div_is_ordered(n + c - 1, MAX_LINES + c - 1, c);
        assert(((n + c - 1) / c) * CHUNK * IX_BYTES <= MAX_CHUNKS * CHUNK * IX_BYTES) by (nonlinear_arith)
            requires
                0 <= (n + c - 1) / c <= MAX_CHUNKS,
        ;
    }
}

/// The index over `f` extends to `f.push(x)` when `x` is one more line.
proof fn lemma_idx_step(f: Fields, x: (Seq<u8>, Seq<u8>), hdr: Seq<Ix>, cks: Seq<Ix>, n: u16)
    requires
        idx_ok(f, hdr, cks),
        n as int == f.len(),
    ensures
        ({
            let f1 = f.push(x);
            let reg = !is_pseudo(x.0);
            let ck = x.0 == lit_cookie();
            let hdr1 = if reg && (!ck || cks.len() == 0) {
                hdr.push(Ix { v: n })
            } else {
                hdr
            };
            let cks1 = if reg && ck {
                cks.push(Ix { v: n })
            } else {
                cks
            };
            idx_ok(f1, hdr1, cks1)
        }),
{
    let f1 = f.push(x);
    let r = regular_first_cookie(f);
    assert(f1.drop_last() =~= f);
    assert(f1.last() == x);
    assert(!is_pseudo(lit_cookie()));
    lemma_find(f, lit_cookie());
    lemma_find(r, lit_cookie());
    assert(r.push(x).drop_last() =~= r);
    assert(cvals(f1, cks) =~= cvals(f, cks));
    if !is_pseudo(x.0) && x.0 == lit_cookie() {
        let c1 = cks.push(Ix { v: n });
        assert(cvals(f1, c1) =~= cvals(f, cks).push(x.1));
        assert(cvals(f1, c1).drop_last() =~= cvals(f, cks));
    }
}

impl ReqIndex {
    pub closed spec fn ok(&self, f: Fields) -> bool {
        &&& self.hdr.wf()
        &&& self.cks.wf()
        &&& idx_ok(f, self.hdr@, self.cks@)
    }

    /// The merged header list's length, then the cookie lines' count.
    pub closed spec fn hl(&self) -> nat {
        self.hdr@.len()
    }

    pub closed spec fn cl(&self) -> nat {
        self.cks@.len()
    }

    pub closed spec fn bytes(&self) -> nat {
        ix_bytes(self.hdr@.len()) + ix_bytes(self.cks@.len())
    }

    pub proof fn lemma_ok(&self, f: Fields)
        requires
            self.ok(f),
            f.len() <= MAX_LINES,
        ensures
            self.bytes() <= index_bytes_max(),
            self.bytes() <= index_own_max() + 2 * IX_BYTES * f.len(),
            self.hl() <= f.len(),
            self.cl() <= f.len(),
    {
        lemma_ix_bytes(self.hdr@.len());
        lemma_ix_bytes(self.cks@.len());
        let (h, k, n) = (self.hdr@.len(), self.cks@.len(), f.len());
        assert(h <= n && k <= n);
        assert((h + 31) * 2 + (k + 31) * 2 <= 2 * 31 * 2 + 2 * 2 * n) by (nonlinear_arith)
            requires
                h <= n,
                k <= n,
        ;
    }

    /// No allocation.
    pub fn new() -> (r: ReqIndex)
        ensures
            r.ok(Seq::empty()),
            r.hl() == 0,
            r.cl() == 0,
            r.bytes() == 0,
    {
        let r = ReqIndex { hdr: Chunks::new(), cks: Chunks::new() };
        proof {
            assert(regular_first_cookie(Seq::<(Seq<u8>, Seq<u8>)>::empty()) =~= Seq::empty());
            assert(cvals(Seq::empty(), r.cks@) =~= Seq::empty());
        }
        r
    }

    /// Indexes line `n` of `ff` from its summary: at most one push onto each list, charged exactly.
    pub fn step_b(&mut self, n: usize, sm: LineSum, Ghost(ff): Ghost<Fields>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).ok(ff.take(n as int)),
            n < ff.len() <= MAX_LINES,
            line_sum_ok(ff, n as int, sm),
            old(bud).n() >= 2 * (4 + CHUNK + MAX_CHUNKS),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self).ok(ff.take(n + 1)),
            old(self).hl() <= final(self).hl() <= old(self).hl() + 1,
            old(self).cl() <= final(self).cl() <= old(self).cl() + 1,
            old(bud).n() - final(bud).n() == chunks_cost(old(self).hl(), final(self).hl()) + chunks_cost(
                old(self).cl(),
                final(self).cl(),
            ),
    {
        let ghost f = ff.take(n as int);
        let ghost x = ff[n as int];
        proof {
            assert(f.push(x) =~= ff.take(n + 1));
            lemma_ask_sizes();
            if sized() {
                lemma_sized();
            }
            let (so, st) = (CHUNKS_SLOT_BYTES as nat, IX_BYTES as nat);
            let (n0, k0) = (self.hdr@.len(), self.cks@.len());
            assert(ix_bytes(n0) == byteq::chunks::chunks_ask(n0, so, st) && ix_bytes(k0) == byteq::chunks::chunks_ask(k0, so, st));
            assert(ix_bytes(n0 + 1) == byteq::chunks::chunks_ask(n0 + 1, so, st));
            assert(ix_bytes(k0 + 1) == byteq::chunks::chunks_ask(k0 + 1, so, st));
            lemma_idx_step(f, x, self.hdr@, self.cks@, n as u16);
            lemma_class(x.0);
            self.hdr.lemma_wf();
            self.cks.lemma_wf();
            assert(chunks_cost(self.hdr@.len(), self.hdr@.len()) == 0);
            assert(chunks_cost(self.cks@.len(), self.cks@.len()) == 0);
        }
        if !sm.pseudo {
            let ck = sm.class == NC_COOKIE;
            if !ck || self.cks.len() == 0 {
                self.hdr.push_w_b(Ix { v: n as u16 }, Tracked(bud));
            }
            if ck {
                self.cks.push_w_b(Ix { v: n as u16 }, Tracked(bud));
            }
        }
    }

    /// The cookie lines' values, in order.
    pub closed spec fn cookies(&self, f: Fields) -> Seq<Seq<u8>> {
        cvals(f, self.cks@)
    }

    /// How many fields the merged list (`request_headers`) holds.
    pub fn count(&self, Ghost(f): Ghost<Fields>) -> (r: usize)
        requires
            self.ok(f),
        ensures
            r == request_headers(f).len(),
    {
        proof {
            lemma_headers_join(f);
        }
        self.hdr.len()
    }

    /// Field `i` of the merged list: its line. A cookie field's value is the `"; "`-join of `cookies`.
    pub fn line(&self, i: usize, Ghost(f): Ghost<Fields>) -> (r: usize)
        requires
            self.ok(f),
            i < request_headers(f).len(),
        ensures
            r < f.len(),
            request_headers(f)[i as int].0 == f[r as int].0,
            f[r as int].0 != lit_cookie() ==> request_headers(f)[i as int].1 == f[r as int].1,
            f[r as int].0 == lit_cookie() ==> request_headers(f)[i as int].1 == join_semi(self.cookies(f)),
    {
        let ghost rf = regular_first_cookie(f);
        proof {
            lemma_headers_join(f);
            lemma_find(rf, lit_cookie());
        }
        let r = self.hdr.get(i).v as usize;
        proof {
            assert(rf[i as int] == f[r as int]);
            if let Some(k) = find_name(rf, lit_cookie()) {
                if f[r as int].0 == lit_cookie() {
                    // the one cookie line `regular_first_cookie` keeps is its first
                    lemma_rfc_one_cookie(f, i as int, k);
                }
            }
        }
        r
    }

    /// How many cookie lines there are.
    pub fn cookie_count(&self, Ghost(f): Ghost<Fields>) -> (r: usize)
        requires
            self.ok(f),
        ensures
            r == self.cookies(f).len(),
    {
        self.cks.len()
    }

    /// Cookie line `k`: its value is `cookies()[k]`.
    pub fn cookie_line(&self, k: usize, Ghost(f): Ghost<Fields>) -> (r: usize)
        requires
            self.ok(f),
            k < self.cookies(f).len(),
        ensures
            r < f.len(),
            f[r as int].1 == self.cookies(f)[k as int],
    {
        self.cks.get(k).v as usize
    }

    /// Drops the index, charged: a constant number of allocations, no drop glue.
    pub fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_index_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == c_index_drop(),
    {
        tick(Tracked(bud), (2 * (1 + 2 * MAX_CHUNKS)) as u64);
    }
}

// =============================================================================
// The request head
// =============================================================================

pub open spec fn some_or_empty(o: Option<Seq<u8>>) -> Seq<u8> {
    match o {
        Some(v) => v,
        None => Seq::empty(),
    }
}

/// The request `rfc_validate_request` returns for lines `f` when they are a valid non-CONNECT request.
pub open spec fn req_view(f: Fields) -> SpecRequest {
    SpecRequest {
        method: some_or_empty(lookup(f, lit_method())),
        scheme: some_or_empty(lookup(f, lit_scheme())),
        authority: request_authority(lookup(f, lit_authority()), lookup(f, lit_host())),
        path: some_or_empty(lookup(f, lit_path())),
        headers: request_headers(f),
    }
}

/// The head `rfc_validate_request` returns for lines `f`, when it accepts them.
pub open spec fn head_view(f: Fields) -> SpecRequestHead {
    match rfc_validate_request(f) {
        Ok(h) => h,
        Err(_) => SpecRequestHead::Request(req_view(f)),
    }
}

/// A validated request head (a request, or a CONNECT, which the connection answers itself), held as its section.
pub struct SecRequest {
    sec: Section,
    x: ValX,
    idx: ReqIndex,
    connect: bool,
}

impl View for SecRequest {
    type V = SpecRequest;

    closed spec fn view(&self) -> SpecRequest {
        req_view(self.sec@)
    }
}

impl SecRequest {
    /// Every head is well formed (`assemble` is its one constructor and nothing mutates it), so a holder of one reads
    /// its size bound without carrying `wf` (C34: the glue holds unanswered heads; `use_type_invariant`).
    #[verifier::type_invariant]
    pub open spec fn inv(&self) -> bool {
        self.wf()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.sec.wf()
        &&& valx_abs(self.x, self.sec@)
        &&& self.idx.ok(self.sec@)
        &&& rfc_validate_request(self.sec@) is Ok
        &&& self.connect == (rfc_validate_request(self.sec@)->Ok_0 is Connect)
    }

    /// The section's lines.
    pub closed spec fn lines(&self) -> Fields {
        self.sec@
    }

    /// The head `rfc_validate_request` gave.
    pub open spec fn head(&self) -> SpecRequestHead {
        head_view(self.lines())
    }

    /// The values the merged cookie header joins, in order.
    pub closed spec fn cookies(&self) -> Seq<Seq<u8>> {
        self.idx.cookies(self.sec@)
    }

    pub closed spec fn bytes(&self) -> nat {
        self.sec.bytes() + self.idx.bytes()
    }

    /// What callers may use of `wf`.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            rfc_validate_request(self.lines()) == Ok::<SpecRequestHead, u64>(self.head()),
            self.head() matches SpecRequestHead::Request(r) ==> r == self@,
            self.bytes() <= head_bytes_max(),
    {
        self.sec.lemma_wf();
        self.idx.lemma_ok(self.sec@);
    }

    /// The head from a finished section: its fold over every line and its index. `None` when
    /// `rfc_validate_request` refuses the lines; the section and the index are then dropped (charged). O(1).
    pub fn assemble(sec: Section, x: ValX, idx: ReqIndex, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<
        SecRequest,
    >)
        requires
            sec.wf(),
            valx_abs(x, sec@),
            idx.ok(sec@),
            old(bud).n() >= c_section_drop() + c_index_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            match r {
                Some(h) => h.wf() && h.lines() == sec@ && rfc_validate_request(sec@) == Ok::<
                    SpecRequestHead,
                    u64,
                >(h.head()),
                None => rfc_validate_request(sec@) is Err,
            },
            old(bud).n() - final(bud).n() <= c_section_drop() + c_index_drop(),
    {
        match x.decide(&sec) {
            None => {
                sec.discard(Tracked(bud));
                idx.discard(Tracked(bud));
                None
            },
            Some(connect) => {
                let r = SecRequest { sec, x, idx, connect };
                proof {
                    assert(r.wf());
                    r.lemma_req();
                }
                Some(r)
            },
        }
    }

    /// A non-CONNECT head's view is `req_view`'s.
    proof fn lemma_req(&self)
        requires
            rfc_validate_request(self.sec@) is Ok,
        ensures
            rfc_validate_request(self.lines()) == Ok::<SpecRequestHead, u64>(self.head()),
            self.head() matches SpecRequestHead::Request(r) ==> r == self@,
    {
        lemma_val_inv(self.sec@);
    }

    /// The head is a CONNECT (the connection answers it 501).
    pub fn is_connect(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.head() is Connect),
    {
        self.connect
    }

    /// The section, read through `Section`'s O(1) accessors.
    pub fn section(&self) -> (r: &Section)
        requires
            self.wf(),
        ensures
            r.wf(),
            r@ == self.lines(),
    {
        &self.sec
    }

    /// The line holding `:method` (a request's or a CONNECT's).
    pub fn method_line(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r < self.lines().len(),
            self.lines()[r as int].0 == lit_method(),
            self.lines()[r as int].1 == self@.method,
    {
        proof {
            lemma_find(self.sec@, lit_method());
            lemma_val_inv(self.sec@);
        }
        self.x.method.unwrap()
    }

    /// The line holding `:scheme` of a request.
    pub fn scheme_line(&self) -> (r: usize)
        requires
            self.wf(),
            !(self.head() is Connect),
        ensures
            r < self.lines().len(),
            self.lines()[r as int].1 == self@.scheme,
    {
        proof {
            lemma_find(self.sec@, lit_scheme());
            lemma_val_inv(self.sec@);
        }
        self.x.scheme.unwrap()
    }

    /// The line holding `:path` of a request.
    pub fn path_line(&self) -> (r: usize)
        requires
            self.wf(),
            !(self.head() is Connect),
        ensures
            r < self.lines().len(),
            self.lines()[r as int].1 == self@.path,
    {
        proof {
            lemma_find(self.sec@, lit_path());
            lemma_val_inv(self.sec@);
        }
        self.x.path.unwrap()
    }

    /// The line holding the request's authority (`:authority`, else `host`), or none (it is empty).
    pub fn authority_line(&self) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match r {
                Some(l) => l < self.lines().len() && self.lines()[l as int].1 == self@.authority,
                None => self@.authority == Seq::<u8>::empty(),
            },
    {
        proof {
            lemma_find(self.sec@, lit_authority());
            lemma_find(self.sec@, lit_host());
        }
        match self.x.authority {
            Some(a) => Some(a),
            None => self.x.host,
        }
    }

    /// The method is `HEAD` (its response carries no content, RFC 9110 §9.3.2). O(1).
    pub fn is_head_method(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.method == crate::conn::lit_head_method()),
    {
        let m = self.method_line();
        let ghost v = self@.method;
        if self.sec.value_len(m) != 4 {
            return false;
        }
        let r = self.sec.value_byte(m, 0) == 72 && self.sec.value_byte(m, 1) == 69 && self.sec.value_byte(m, 2) == 65
            && self.sec.value_byte(m, 3) == 68;
        proof {
            if r {
                assert(v =~= crate::conn::lit_head_method());
            }
        }
        r
    }

    /// How many headers the merged list holds.
    pub fn header_count(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self@.headers.len(),
    {
        self.idx.count(Ghost(self.sec@))
    }

    /// Header `i` of the merged list: its line. A cookie header's value is the `"; "`-join of `cookies()`.
    pub fn header_line(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i < self@.headers.len(),
        ensures
            r < self.lines().len(),
            self@.headers[i as int].0 == self.lines()[r as int].0,
            self.lines()[r as int].0 != lit_cookie() ==> self@.headers[i as int].1 == self.lines()[r as int].1,
            self.lines()[r as int].0 == lit_cookie() ==> self@.headers[i as int].1 == join_semi(self.cookies()),
    {
        self.idx.line(i, Ghost(self.sec@))
    }

    /// How many cookie lines the request has.
    pub fn cookie_count(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.cookies().len(),
    {
        self.idx.cookie_count(Ghost(self.sec@))
    }

    /// Cookie line `k`: its value is `cookies()[k]`.
    pub fn cookie_line(&self, k: usize) -> (r: usize)
        requires
            self.wf(),
            k < self.cookies().len(),
        ensures
            r < self.lines().len(),
            self.lines()[r as int].1 == self.cookies()[k as int],
    {
        self.idx.cookie_line(k, Ghost(self.sec@))
    }

    /// Drops the head, charged: a constant (ruling R2).
    pub fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_section_drop() + c_index_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == c_section_drop() + c_index_drop(),
    {
        self.sec.discard(Tracked(bud));
        self.idx.discard(Tracked(bud));
    }
}

// =============================================================================
// The trailer section
// =============================================================================

/// A request's trailer section, held as its section and the index of its merged list. Its view is what the application
/// is given: the fields in order, several cookie lines joined into one (RFC 9114 §4.2.1 says it of every field section).
pub struct SecTrailers {
    sec: Section,
    idx: ReqIndex,
}

impl View for SecTrailers {
    type V = Fields;

    closed spec fn view(&self) -> Fields {
        request_headers(self.sec@)
    }
}

impl SecTrailers {
    /// Every trailer section is well formed (as `SecRequest::inv`), so the application that is given one can read it.
    #[verifier::type_invariant]
    pub open spec fn inv(&self) -> bool {
        self.wf()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.sec.wf()
        &&& self.idx.ok(self.sec@)
    }

    /// The section's lines.
    pub closed spec fn lines(&self) -> Fields {
        self.sec@
    }

    /// The values the merged cookie field joins, in order.
    pub closed spec fn cookies(&self) -> Seq<Seq<u8>> {
        self.idx.cookies(self.sec@)
    }

    pub closed spec fn bytes(&self) -> nat {
        self.sec.bytes() + self.idx.bytes()
    }

    /// What callers may use of `wf`.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@ == request_headers(self.lines()),
            self.bytes() <= head_bytes_max(),
    {
        self.sec.lemma_wf();
        self.idx.lemma_ok(self.sec@);
    }

    /// The trailers of a finished section and its index. O(1).
    pub fn assemble(sec: Section, idx: ReqIndex) -> (r: SecTrailers)
        requires
            sec.wf(),
            idx.ok(sec@),
        ensures
            r.wf(),
            r.lines() == sec@,
            r@ == request_headers(sec@),
    {
        SecTrailers { sec, idx }
    }

    /// No trailers: no allocation.
    pub fn empty() -> (r: SecTrailers)
        ensures
            r.wf(),
            r@ == Seq::<(Seq<u8>, Seq<u8>)>::empty(),
    {
        SecTrailers { sec: Section::empty(), idx: ReqIndex::new() }
    }

    /// The section the lines are read from.
    pub fn section(&self) -> (r: &Section)
        requires
            self.wf(),
        ensures
            r.wf(),
            r@ == self.lines(),
    {
        &self.sec
    }

    /// How many fields the merged list holds.
    pub fn len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self@.len(),
    {
        self.idx.count(Ghost(self.sec@))
    }

    /// Field `i` of the merged list: its line. A cookie field's value is the `"; "`-join of `cookies()`.
    pub fn line(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r < self.lines().len(),
            self@[i as int].0 == self.lines()[r as int].0,
            self.lines()[r as int].0 != lit_cookie() ==> self@[i as int].1 == self.lines()[r as int].1,
            self.lines()[r as int].0 == lit_cookie() ==> self@[i as int].1 == join_semi(self.cookies()),
    {
        self.idx.line(i, Ghost(self.sec@))
    }

    /// How many cookie lines the trailers have.
    pub fn cookie_count(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.cookies().len(),
    {
        self.idx.cookie_count(Ghost(self.sec@))
    }

    /// Cookie line `k`: its value is `cookies()[k]`.
    pub fn cookie_line(&self, k: usize) -> (r: usize)
        requires
            self.wf(),
            k < self.cookies().len(),
        ensures
            r < self.lines().len(),
            self.lines()[r as int].1 == self.cookies()[k as int],
    {
        self.idx.cookie_line(k, Ghost(self.sec@))
    }

    /// Drops the trailers, charged: a constant (ruling R2).
    pub fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_section_drop() + c_index_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == c_section_drop() + c_index_drop(),
    {
        self.sec.discard(Tracked(bud));
        self.idx.discard(Tracked(bud));
    }
}

/// `regular_first_cookie` keeps at most one cookie line.
proof fn lemma_rfc_one_cookie(f: Fields, i: int, k: int)
    requires
        find_name(regular_first_cookie(f), lit_cookie()) == Some(k),
        0 <= i < regular_first_cookie(f).len(),
        regular_first_cookie(f)[i].0 == lit_cookie(),
    ensures
        i == k,
    decreases f.len(),
{
    let r = regular_first_cookie(f);
    lemma_find(r, lit_cookie());
    if f.len() > 0 {
        let p = f.drop_last();
        let rp = regular_first_cookie(p);
        let x = f.last();
        lemma_find(rp, lit_cookie());
        if r == rp {
            lemma_rfc_one_cookie(p, i, k);
        } else {
            assert(r == rp.push(x));
            assert(rp.push(x).drop_last() =~= rp);
            if i < rp.len() {
                assert(r[i] == rp[i]);
                if find_name(rp, lit_cookie()) is None {
                    assert(rp[i].0 != lit_cookie());
                } else {
                    assert(find_name(r, lit_cookie()) == find_name(rp, lit_cookie()));
                    lemma_rfc_one_cookie(p, i, k);
                }
            } else {
                // `x` is the line pushed: a cookie pushed only when `rp` holds none
                assert(find_name(rp, lit_cookie()) is None);
            }
        }
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<Ix>() <= IX_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<Ix>>>() <= CHUNKS_SLOT_BYTES);
