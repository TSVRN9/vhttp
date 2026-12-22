//! RFC 9000 §19.6, §12.4: the CRYPTO frames a connection holds are those of the packets given to `on_datagram`, each at its
//! packet's level (rx_ev.rs threads `came` through the datagram's work).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::frame::SpecFrame;
use crate::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use crate::reassembly::frames_grown;

verus! {

/// `f` is the CRYPTO frame `e`: offset and data.
pub open spec fn crypto_frame_is(f: SpecFrame, e: (nat, Seq<u8>)) -> bool {
    f matches SpecFrame::Crypto { offset, data } && offset as nat == e.0 && data == e.1
}

/// `e` is a CRYPTO frame of a packet of `ps`, of level `k`.
pub open spec fn came_in(ps: Seq<SpecPlain>, k: PacketKind, e: (nat, Seq<u8>)) -> bool {
    exists|p: int, j: int|
        0 <= p < ps.len() && ps[p].kind == k && 0 <= j < ps[p].frames.len() && crypto_frame_is(#[trigger] ps[p].frames[j], e)
}

/// Level `k`'s frames from `o` to `n`: those of `o`, then frames of packets of `ps`.
#[verifier::opaque]
pub open spec fn came(o: Seq<(nat, Seq<u8>)>, n: Seq<(nat, Seq<u8>)>, k: PacketKind, ps: Seq<SpecPlain>) -> bool {
    &&& frames_grown(o, n)
    &&& forall|i: int| o.len() <= i < n.len() ==> came_in(ps, k, #[trigger] n[i])
}

pub proof fn lemma_came_nil(o: Seq<(nat, Seq<u8>)>, k: PacketKind, ps: Seq<SpecPlain>)
    ensures
        came(o, o, k, ps),
{
    reveal(came);
}

pub proof fn lemma_came_cat(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>, c: Seq<(nat, Seq<u8>)>, k: PacketKind, ps: Seq<SpecPlain>)
    requires
        came(a, b, k, ps),
        came(b, c, k, ps),
    ensures
        came(a, c, k, ps),
{
    reveal(came);
    crate::reassembly::lemma_grown_trans(a, b, c);
    assert forall|i: int| a.len() <= i < c.len() implies came_in(ps, k, #[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

pub proof fn lemma_came_one(o: Seq<(nat, Seq<u8>)>, k: PacketKind, ps: Seq<SpecPlain>, p: int, j: int, e: (nat, Seq<u8>))
    requires
        0 <= p < ps.len(),
        ps[p].kind == k,
        0 <= j < ps[p].frames.len(),
        crypto_frame_is(ps[p].frames[j], e),
    ensures
        came(o, o.push(e), k, ps),
{
    reveal(came);
    assert(came_in(ps, k, e));
}

impl Connection {
    /// The CRYPTO frames that arrived since `o` are those of the packets `ps`, each at its packet's level.
    pub open(super) spec fn crypto_came(&self, o: Connection, ps: Seq<SpecPlain>) -> bool {
        forall|k: PacketKind| came(o.crypto_frames(k), #[trigger] self.crypto_frames(k), k, ps)
    }

    /// No CRYPTO frame arrived since `o`.
    pub open(super) spec fn frames_same(&self, o: Connection) -> bool {
        &&& self.crx_i.history() == o.crx_i.history()
        &&& self.crx_h.history() == o.crx_h.history()
        &&& self.crx_1.history() == o.crx_1.history()
    }

    /// At most the CRYPTO frame (`offset`, `data`) arrived since `o`, at level `k`; if it was taken (`ok`), its bytes did.
    pub(super) open(super) spec fn crypto_took(&self, o: Connection, k: PacketKind, offset: u64, data: Seq<u8>, ok: bool) -> bool {
        &&& forall|j: PacketKind| #[trigger] self.crypto_frames(j) == o.crypto_frames(j) || (j == k && self.crypto_frames(j)
            == o.crypto_frames(j).push((offset as nat, data)))
        &&& ok ==> self.got(o, k, seq![SpecFrame::Crypto { offset, data }])
    }

    pub(super) proof fn lemma_came_same(a: Connection, b: Connection, ps: Seq<SpecPlain>)
        requires
            b.frames_same(a),
        ensures
            b.crypto_came(a, ps),
    {
        assert forall|k: PacketKind| came(a.crypto_frames(k), #[trigger] b.crypto_frames(k), k, ps) by {
            assert(b.crypto_frames(k) == a.crypto_frames(k));
            lemma_came_nil(a.crypto_frames(k), k, ps);
        }
    }

    pub(super) proof fn lemma_came_trans(a: Connection, b: Connection, c: Connection, ps: Seq<SpecPlain>)
        requires
            b.crypto_came(a, ps),
            c.crypto_came(b, ps),
        ensures
            c.crypto_came(a, ps),
    {
        assert forall|k: PacketKind| came(a.crypto_frames(k), #[trigger] c.crypto_frames(k), k, ps) by {
            assert(came(a.crypto_frames(k), b.crypto_frames(k), k, ps));
            lemma_came_cat(a.crypto_frames(k), b.crypto_frames(k), c.crypto_frames(k), k, ps);
        }
    }

    pub(super) proof fn lemma_came_took(a: Connection, b: Connection, ps: Seq<SpecPlain>, p: int, j: int, offset: u64, data: Seq<u8>, ok: bool)
        requires
            0 <= p < ps.len(),
            0 <= j < ps[p].frames.len(),
            ps[p].frames[j] == (SpecFrame::Crypto { offset, data }),
            b.crypto_took(a, ps[p].kind, offset, data, ok),
        ensures
            b.crypto_came(a, ps),
    {
        assert forall|k: PacketKind| came(a.crypto_frames(k), #[trigger] b.crypto_frames(k), k, ps) by {
            if b.crypto_frames(k) == a.crypto_frames(k) {
                lemma_came_nil(a.crypto_frames(k), k, ps);
            } else {
                lemma_came_one(a.crypto_frames(k), k, ps, p, j, (offset as nat, data));
            }
        }
    }
}

} // verus!
