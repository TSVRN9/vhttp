//! `H3Conn`'s memory (T7): its own size, and per tracked stream its entry (box and tree node) and the bytes its
//! machine and held trailer section requested. `lemma_mem` bounds it by `mem_h3()`: at most `H3_MAX_PEER_STREAMS`
//! request and `H3_MAX_PEER_UNI` uni streams (`counts_ok`), a request's decoder or its trailer section (never both:
//! `ReqStream::in_trailers`), a uni stream's token queues and identifier set.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::req_stream::hd_bytes_max;
#[cfg(verus_keep_ghost)]
use crate::uni_tok::uni_bytes_max;

verus! {

/// An `H3Conn`'s own bytes, at most (rustc checks it, at the end of this file).
pub const H3_CONN_BYTES: usize = 128;

/// A request entry's box and its tree node, at most (checked like `H3_CONN_BYTES`).
pub const REQ_ENTRY_BYTES: usize = 896;

/// A uni entry's box and its tree node, at most (checked like `H3_CONN_BYTES`).
pub const UNI_ENTRY_BYTES: usize = 256;

/// A request entry's bytes: the entry, its machine's requested bytes, its held trailer section's.
pub(super) open spec fn req_bytes(e: ReqEntry) -> nat {
    REQ_ENTRY_BYTES as nat + e.stream.bytes() + match e.trailers {
        Some(s) => s.bytes(),
        None => 0,
    }
}

/// A uni entry's bytes: the entry and its machine's requested bytes.
pub(super) open spec fn uni_bytes(e: UniEntry) -> nat {
    UNI_ENTRY_BYTES as nat + e.stream.bytes()
}

pub(super) open spec fn reqs_bytes(s: Seq<(u64, Box<ReqEntry>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        reqs_bytes(s.drop_last()) + req_bytes(*s.last().1)
    }
}

pub(super) open spec fn unis_bytes(s: Seq<(u64, Box<UniEntry>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        unis_bytes(s.drop_last()) + uni_bytes(*s.last().1)
    }
}

/// A request entry's most bytes.
pub open spec fn req_bytes_max() -> nat {
    REQ_ENTRY_BYTES as nat + hd_bytes_max()
}

/// A uni entry's most bytes.
pub open spec fn uni_bytes_max_e() -> nat {
    UNI_ENTRY_BYTES as nat + uni_bytes_max()
}

impl H3Conn {
    /// The memory the connection holds.
    pub closed spec fn mem_len(&self) -> nat {
        H3_CONN_BYTES as nat + reqs_bytes(seq(self.reqs)) + unis_bytes(seq(self.unis))
    }
}

/// Each entry's bytes are at most `m`, so the sequence's at most `len · m`.
proof fn lemma_reqs_bytes(s: Seq<(u64, Box<ReqEntry>)>, m: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> req_bytes(*(#[trigger] s[i]).1) <= m,
    ensures
        reqs_bytes(s) <= s.len() * m,
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies req_bytes(*(#[trigger] d[i]).1) <= m by {
            assert(d[i] == s[i]);
        }
        lemma_reqs_bytes(d, m);
        assert(req_bytes(*s[s.len() - 1].1) <= m);
        assert(d.len() * m + m == s.len() * m) by (nonlinear_arith)
            requires
                d.len() + 1 == s.len(),
        ;
    }
}

/// Each entry's bytes are at most `m`, so the sequence's at most `len · m`.
proof fn lemma_unis_bytes(s: Seq<(u64, Box<UniEntry>)>, m: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> uni_bytes(*(#[trigger] s[i]).1) <= m,
    ensures
        unis_bytes(s) <= s.len() * m,
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies uni_bytes(*(#[trigger] d[i]).1) <= m by {
            assert(d[i] == s[i]);
        }
        lemma_unis_bytes(d, m);
        assert(uni_bytes(*s[s.len() - 1].1) <= m);
        assert(d.len() * m + m == s.len() * m) by (nonlinear_arith)
            requires
                d.len() + 1 == s.len(),
        ;
    }
}

/// A well-formed request entry's bytes are at most `req_bytes_max`: its decoder or its trailer section, never both.
proof fn lemma_req_bytes(e: ReqEntry)
    requires
        req_entry_ok(e),
    ensures
        req_bytes(e) <= req_bytes_max(),
{
    e.stream.lemma_wf();
    if let Some(s) = e.trailers {
        crate::head::SecTrailers::lemma_wf(&s);
    }
}

/// A live uni entry's bytes are at most `uni_bytes_max_e`.
proof fn lemma_uni_bytes(e: UniEntry)
    requires
        e.stream.wf(),
        !e.stream.done(),
    ensures
        uni_bytes(e) <= uni_bytes_max_e(),
{
    e.stream.lemma_live_mem();
    e.stream.lemma_mem();
}

/// What an `H3Conn` holds at most: itself and a full table of each stream type.
pub open spec fn h3_conn_parts() -> nat {
    H3_CONN_BYTES as nat + (H3_MAX_PEER_STREAMS as nat) * req_bytes_max() + (H3_MAX_PEER_UNI as nat) * uni_bytes_max_e()
}

/// `mem_h3()` covers them.
pub proof fn lemma_h3_conn_parts()
    ensures
        h3_conn_parts() <= crate::api::mem_h3(),
{
    lemma_mem_consts();
    crate::api::lemma_h3_cost_values();
}

/// The most bytes of the entry constants and the machines' (`mem_h3()` = 4,194,304).
pub(super) proof fn lemma_mem_consts()
    ensures
        req_bytes_max() == 896 + 38_663,
        uni_bytes_max_e() == 256 + 20_560,
        H3_CONN_BYTES as nat + (H3_MAX_PEER_STREAMS as nat) * req_bytes_max() + (H3_MAX_PEER_UNI as nat) * uni_bytes_max_e()
            <= 0x40_0000,
{
    assert(hd_bytes_max() == 38_663) by (compute_only);
    assert(uni_bytes_max() == 20_560) by (compute_only);
}

impl H3Conn {
    /// A well-formed connection holds at most `mem_h3()` bytes.
    pub(super) proof fn lemma_mem(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() <= crate::api::mem_h3(),
            seq(self.reqs).len() <= self.mem_len(),
            seq(self.unis).len() <= self.mem_len(),
    {
        let c = *self;
        lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
        reveal(reqs_ok);
        reveal(unis_ok);
        let (sr, su) = (seq(c.reqs), seq(c.unis));
        lemma_wf_sorted(c.reqs);
        lemma_wf_sorted(c.unis);
        assert forall|i: int| 0 <= i < sr.len() implies req_bytes(*(#[trigger] sr[i]).1) <= req_bytes_max() by {
            lemma_mview_at(sr, i);
            assert(tv(c.reqs).contains_key(sr[i].0));
            lemma_req_bytes(*sr[i].1);
        }
        assert forall|i: int| 0 <= i < su.len() implies uni_bytes(*(#[trigger] su[i]).1) <= uni_bytes_max_e() by {
            lemma_mview_at(su, i);
            assert(tv(c.unis).contains_key(su[i].0));
            lemma_uni_bytes(*su[i].1);
        }
        lemma_reqs_bytes(sr, req_bytes_max());
        lemma_unis_bytes(su, uni_bytes_max_e());
        lemma_mem_consts();
        crate::api::lemma_h3_cost_values();
        assert(sr.len() * req_bytes_max() <= H3_MAX_PEER_STREAMS * req_bytes_max()) by (nonlinear_arith)
            requires
                sr.len() <= H3_MAX_PEER_STREAMS,
        ;
        assert(su.len() * uni_bytes_max_e() <= H3_MAX_PEER_UNI * uni_bytes_max_e()) by (nonlinear_arith)
            requires
                su.len() <= H3_MAX_PEER_UNI,
        ;
        assert(sr.len() <= reqs_bytes(sr)) by {
            lemma_reqs_count(sr);
        }
        assert(su.len() <= unis_bytes(su)) by {
            lemma_unis_count(su);
        }
    }
}

/// Each entry takes at least one byte.
proof fn lemma_reqs_count(s: Seq<(u64, Box<ReqEntry>)>)
    ensures
        s.len() <= reqs_bytes(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_reqs_count(s.drop_last());
    }
}

/// Each entry takes at least one byte.
proof fn lemma_unis_count(s: Seq<(u64, Box<UniEntry>)>)
    ensures
        s.len() <= unis_bytes(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_unis_count(s.drop_last());
    }
}

} // verus!

// The entry and connection sizes `mem_len` is stated with.
const _: () = assert!(core::mem::size_of::<H3Conn>() <= H3_CONN_BYTES);
const _: () = assert!(
    core::mem::size_of::<byteq::avl::Node<Box<ReqEntry>>>() + core::mem::size_of::<ReqEntry>() <= REQ_ENTRY_BYTES
);
const _: () = assert!(
    core::mem::size_of::<byteq::avl::Node<Box<UniEntry>>>() + core::mem::size_of::<UniEntry>() <= UNI_ENTRY_BYTES
);
