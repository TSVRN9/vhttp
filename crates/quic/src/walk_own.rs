//! Which of a datagram's packets the walk over it hands on: those to the connection ID that its first packet has (RFC 9000 §12.2). A packet to another
//! ID is not one that a client may send there, and it is ignored, as is an error in it.
#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::VARINT_MAX;

use crate::aead::{SpecKeyPair, SpecKeys};
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::header_dcid;
use crate::cid::{eq_bytes, LOCAL_CID_LEN};
use crate::datagram::*;
use crate::header::*;
use crate::protect::*;
use byteq::capvec::CapVec;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers SHOULD ignore any subsequent packets with a different
//# Destination Connection ID than the first packet in the datagram.
/// `c` is the Destination Connection ID of the first packet of `d`, opened or not (with no header there, no packet of `d` opens).
#[verifier::opaque]
pub open spec fn first_id(d: Seq<u8>, c: Seq<u8>) -> bool {
    rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) ==> c == header_dcid(h)
}

/// What the walk over `d` makes of a step `s`: a packet, or an error, to another connection ID than the first packet's is ignored.
pub open spec fn walk_own(d: Seq<u8>, s: (Option<SpecPlain>, nat, Option<(u64, SpecPlain)>)) -> (Option<SpecPlain>, nat, Option<(u64, SpecPlain)>) {
    (
        match s.0 {
            Some(p) if first_id(d, p.dcid) => s.0,
            _ => None,
        },
        s.1,
        match s.2 {
            Some((c, h)) if first_id(d, h.dcid) => s.2,
            _ => None,
        },
    )
}

/// A packet that `rfc_unprotect` opens at the front of `b`, or finds in error there, is to the connection ID of its header.
pub proof fn lemma_unprotect_id(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    ensures
        rfc_unprotect(b, keys, largest) matches Ok((Some(p), _)) ==> first_id(b, p.dcid),
        rfc_unprotect(b, keys, largest) matches Err((_, h)) ==> first_id(b, h.dcid),
{
    hide(rfc_open);
    reveal(first_id);
}

/// The first packet of `d` has a long header: only behind such a one there is another.
#[verifier::opaque]
pub(crate) open spec fn goes_on(d: Seq<u8>) -> bool {
    rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { .. })
}

pub(crate) proof fn lemma_goes_on(d: Seq<u8>)
    ensures
        front_len(d) < d.len() ==> goes_on(d),
{
    reveal(goes_on);
}

/// Whether the packet at `off` of `d`, to `c`, is to the connection ID of the first packet of `d` (`first_id`).
pub(crate) fn to_first(d: &[u8], off: usize, c: &[u8]) -> (r: bool)
    requires
        off == 0 ==> first_id(d@, c@),
        off > 0 ==> goes_on(d@),
    ensures
        r == first_id(d@, c@),
{
    if off == 0 {
        return true;
    }
    reveal(first_id);
    reveal(goes_on);
    let n = d[5] as usize;
    let x = slice_subrange(d, 6, 6 + n);
    eq_bytes(x, c)
}

/// One step of the walk over `d` (`walk_own`): what the packet at `off` came to (`res`) goes to the packets, or is the last error so far, unless it is to
/// another connection ID than the first packet.
pub(crate) fn keep_own(d: &[u8], off: usize, Ghost(b): Ghost<Seq<u8>>, res: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>, packets: &mut CapVec<PlainPacket>,
    error: &mut Option<(u64, PlainPacket)>, earlier: &mut Vec<(u64, PlainPacket)>)
    requires
        errors_wf(old(earlier)@),
        old(packets).wf(),
        old(packets)@.len() < old(packets).cap(),
        off == 0 ==> (res matches Ok((Some(p), _)) ==> first_id(d@, p.dcid@)) && (res matches Err((_, h)) ==> first_id(d@, h.dcid@)),
        off > 0 ==> goes_on(d@),
        res matches Ok((Some(p), _)) ==> plain_wf(p@),
        res matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        forall|i: int| 0 <= i < old(packets)@.len() ==> plain_wf(#[trigger] old(packets)@[i]@),
        *old(error) matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
    ensures
        errors_wf(final(earlier)@),
        final(packets).wf() && final(packets).cap() == old(packets).cap(),
        ({
            let (p, _, e) = walk_own(d@, walk_step(b, unprotect_view(res)));
            &&& plains_view(final(packets)@) == match p {
                Some(q) => plains_view(old(packets)@).push(q),
                None => plains_view(old(packets)@),
            }
            &&& error_view(*final(error)) == last_error(error_view(*old(error)), e)
        }),
        forall|i: int| 0 <= i < final(packets)@.len() ==> plain_wf(#[trigger] final(packets)@[i]@),
        *final(error) matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        final(packets)@ == old(packets)@ || (res matches Ok((Some(p), _)) && final(packets)@ == old(packets)@.push(p)),
{
    match res {
        Err(e) => {
            if to_first(d, off, e.1.dcid.as_slice()) {
                // Judged once the packets behind it are; the one it displaces stays to be judged too.
                if let Some(x) = error.take() {
                    earlier.push(x);
                }
                *error = Some(e);
            }
        },
        Ok((Some(q), _)) => {
            if to_first(d, off, q.dcid.as_slice()) {
                packets.push(q);
                assert(packets@ =~= old(packets)@.push(q));
                assert(plains_view(packets@) =~= plains_view(old(packets)@).push(q@));
            }
        },
        Ok((None, _)) => {},
    }
}

} // verus!
