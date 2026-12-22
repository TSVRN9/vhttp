//! What CRYPTO frames carry (RFC 9001 §4.1.3, RFC 9000 §19.6): a packet of a level holds bytes TLS wrote for that level, at
//! their offsets in its stream, and nothing else. `transmit_ok` states it of every datagram.
use super::*;

verus! {

/// Every CRYPTO frame of `sf` is a piece of `w`, the bytes its level's stream was written.
pub open spec fn crypto_in(sf: Seq<SpecFrame>, w: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> (#[trigger] sf[i] matches SpecFrame::Crypto { offset, data } ==> {
        &&& offset + data.len() <= w.len()
        &&& data == w.subrange(offset as int, offset + data.len())
    })
}

impl Connection {
    /// TLS wrote nothing between `o` and `self`.
    pub(super) open(super) spec fn written_same(&self, o: Connection) -> bool {
        &&& self.ctx_i.all_written() == o.ctx_i.all_written()
        &&& self.ctx_h.all_written() == o.ctx_h.all_written()
    }

    /// `sf` in a packet of space `k`: the CRYPTO frames are that level's bytes.
    pub(super) open(super) spec fn crypto_sent_ok(&self, sf: Seq<SpecFrame>, k: PacketKind) -> bool {
        crypto_in(sf, self.crypto_written_spec(k))
    }

    pub(super) proof fn lemma_written_same(&self, o: Connection)
        requires
            self.written_same(o),
        ensures
            forall|k: PacketKind| #[trigger] self.crypto_written_spec(k) == o.crypto_written_spec(k),
    {
    }
}

/// Frames after `a` that are no CRYPTO frame.
pub(super) proof fn lemma_crypto_in_extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>, w: Seq<u8>)
    requires
        crypto_in(a, w),
        extends(a, b),
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Crypto),
    ensures
        crypto_in(b, w),
{
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i] matches SpecFrame::Crypto { offset, data } ==> offset
        + data.len() <= w.len() && data == w.subrange(offset as int, offset + data.len())) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
}

} // verus!
