//! When CRYPTO frames may end the connection with CRYPTO_BUFFER_EXCEEDED (RFC 9000 §7.5), read off the frames received
//! only, as `rfc_close.rs` does for the stream frames. No frame must: the MUST binds an endpoint out of buffer, and how
//! much it has beyond 4096 bytes is its own choice. `crypto_tied` says that our record of a level judges as they do.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::codes::CRYPTO_BUFFER_EXCEEDED;
#[cfg(verus_keep_ghost)]
use crate::conn::crypto_moves;
#[cfg(verus_keep_ghost)]
use crate::crypto_stream::{crypto_contiguous, crypto_floor_exceeded};
#[allow(unused_imports)]
use crate::crypto_stream::CryptoStream;
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[allow(unused_imports)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::reassembly::{lemma_contiguous_exists, lemma_received_push, rfc_contiguous, rfc_received};
#[allow(unused_imports)]
use crate::rfc_conn::RxFr;

verus! {

broadcast use vstd::set_lib::range_set_properties;

/// The offsets of the CRYPTO stream of level `k` received.
pub open spec fn crypto_got(g: Seq<RxFr>, k: PacketKind) -> Set<nat>
    decreases g.len(),
{
    if g.len() == 0 {
        Set::empty()
    } else {
        let s = crypto_got(g.drop_last(), k);
        match g.last().f {
            SpecFrame::Crypto { offset, data } => if g.last().k == k {
                s + Set::<nat>::range(offset as nat, offset as nat + data.len())
            } else {
                s
            },
            _ => s,
        }
    }
}

/// Those with an offset missing before them: TLS cannot take them yet, so they are buffered.
pub open spec fn out_of_order(s: Set<nat>) -> Set<nat> {
    s.filter(|p: nat| exists|q: nat| q < p && !#[trigger] s.contains(q))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
//# Implementations MUST support buffering at least 4096 bytes of data
//# received in out-of-order CRYPTO frames.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
//# If an endpoint does not expand its buffer, it MUST close
//# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
/// The CRYPTO frame `x`, received after `g`, may end the connection, `c` a code for it.
pub open spec fn crypto_may(g: Seq<RxFr>, x: RxFr, c: u64) -> bool {
    c == CRYPTO_BUFFER_EXCEEDED && out_of_order(crypto_got(g.push(x), x.k)).len() > 4096
}

/// `s` holds what `g` brought of level `k`.
#[verifier::opaque]
pub open spec fn crypto_tied(g: Seq<RxFr>, k: PacketKind, s: CryptoStream) -> bool {
    &&& s.wf()
    &&& forall|p: nat| #[trigger] crypto_got(g, k).contains(p) <==> rfc_received(s.inserted_frames()).contains_key(p)
}

/// The offsets `x` brings to level `k`.
pub open spec fn brings(x: RxFr, k: PacketKind, p: nat) -> bool {
    x.k == k && (x.f matches SpecFrame::Crypto { offset, data } && offset <= p < offset + data.len())
}

proof fn lemma_got_push(g: Seq<RxFr>, x: RxFr, k: PacketKind)
    ensures
        forall|p: nat| #[trigger] crypto_got(g.push(x), k).contains(p) <==> crypto_got(g, k).contains(p) || brings(x, k, p),
{
    assert(g.push(x).drop_last() =~= g);
    assert(g.push(x).last() == x);
}

pub proof fn lemma_crypto_may(g: Seq<RxFr>, s: CryptoStream, x: RxFr, offset: u64, data: Seq<u8>)
    requires
        crypto_tied(g, x.k, s),
        x.f == (SpecFrame::Crypto { offset, data }),
        crypto_floor_exceeded(s, offset, data),
    ensures
        crypto_may(g, x, CRYPTO_BUFFER_EXCEEDED),
{
    reveal(crypto_tied);
    lemma_got_push(g, x, x.k);
    let got = crypto_got(g.push(x), x.k);
    let m = rfc_received(s.inserted_frames().push((offset as nat, data)));
    lemma_received_push(s.inserted_frames(), offset as nat, data);
    lemma_contiguous_exists(m);
    assert forall|p: nat| #[trigger] got.contains(p) <==> m.contains_key(p) by {
        assert(crypto_got(g, x.k).contains(p) <==> rfc_received(s.inserted_frames()).contains_key(p));
    }
    let a = m.dom().filter(|p: nat| p > rfc_contiguous(m));
    assert forall|p: nat| #[trigger] a.contains(p) <==> out_of_order(got).contains(p) by {
        if p > rfc_contiguous(m) {
            assert(!got.contains(rfc_contiguous(m)));
        }
    }
    assert(a =~= out_of_order(got));
}

pub proof fn lemma_crypto_ran(g: Seq<RxFr>, s: CryptoStream, x: RxFr, offset: u64, data: Seq<u8>, s2: CryptoStream)
    requires
        crypto_tied(g, x.k, s),
        x.f == (SpecFrame::Crypto { offset, data }),
        crypto_moves(s, offset, data, s2),
    ensures
        crypto_tied(g.push(x), x.k, s2),
{
    reveal(crypto_tied);
    lemma_got_push(g, x, x.k);
    let m = rfc_received(s.inserted_frames());
    lemma_received_push(s.inserted_frames(), offset as nat, data);
    lemma_contiguous_exists(m);
    s.lemma_wf();
    assert(crypto_contiguous(s) == rfc_contiguous(m));
    assert forall|p: nat| #[trigger] crypto_got(g.push(x), x.k).contains(p) <==> rfc_received(s2.inserted_frames()).contains_key(p) by {
        assert(crypto_got(g, x.k).contains(p) <==> m.contains_key(p));
    }
}

/// A frame of another level or kind.
pub proof fn lemma_crypto_other(g: Seq<RxFr>, k: PacketKind, s: CryptoStream, x: RxFr)
    requires
        crypto_tied(g, k, s),
        !(x.f is Crypto) || x.k != k,
    ensures
        crypto_tied(g.push(x), k, s),
{
    reveal(crypto_tied);
    lemma_got_push(g, x, k);
    assert forall|p: nat| #[trigger] crypto_got(g.push(x), k).contains(p) <==> rfc_received(s.inserted_frames()).contains_key(p) by {
        assert(crypto_got(g, k).contains(p) <==> rfc_received(s.inserted_frames()).contains_key(p));
    }
}

/// A step that receives nothing: what TLS has read may move.
pub proof fn lemma_crypto_kept(g: Seq<RxFr>, k: PacketKind, s: CryptoStream, s2: CryptoStream)
    requires
        crypto_tied(g, k, s),
        s2.wf(),
        s2.inserted_frames() == s.inserted_frames(),
    ensures
        crypto_tied(g, k, s2),
{
    reveal(crypto_tied);
}

pub proof fn lemma_crypto_new(k: PacketKind, s: CryptoStream)
    requires
        s.wf(),
        s.inserted_frames().len() == 0,
    ensures
        crypto_tied(Seq::empty(), k, s),
{
    reveal(crypto_tied);
}

} // verus!
