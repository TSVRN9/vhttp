//! The client's connection IDs by the master clause: which packets and which addresses one may serve (RFC 9000 §9.5, §19.15, §19.16).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// MM-198 (fixed), which was too strict: the client gave the ID `c` as its number `q`, the server retired that, and the client gave `c` again as
/// `r`. Its packets under `c` were refused as long as a RETIRE_CONNECTION_ID for `q` went again, and refused at a second address. Such a client
/// breaks §5.1, but a server need not notice (§19.15).
pub proof fn lemma_given_twice_rejects(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, q: u64, r: u64, x: Addr, i: int)
    requires
        q != r && is_seq(frames_in(h, a), a, q, c) && is_seq(frames_in(h, a), a, r, c),
        0 <= i < frames_in(h, a).len(),
        frames_in(h, a)[i].f matches SpecFrame::NewConnectionId { seq, cid, .. } && seq == r && cid == c,
        !we_retired(h, a, r),
    ensures
        twice_given(h, a, c),
        cid_for(h, a, c, x),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
//# NOT refer to the Destination Connection ID field of the packet in
//# which the frame is contained.
/// The breach: a packet under an ID retires that ID, and the client gave it under no other number, or that is retired too (which passed while
/// two numbers were excuse enough).
pub proof fn lemma_own_retired_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    j: int, i: int, q: u64)
    requires
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] == SpecFrame::RetireConnectionId(q),
        is_seq(frames_in(h, a), a, q, ps[j].dcid),
        forall|s: u64| s != q && #[trigger] is_seq(frames_in(h, a), a, s, ps[j].dcid) ==> we_retired(h, a, s),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
    assert(!retires_other(h, a, ps[j])) by {
        assert(ps[j].frames[i] is RetireConnectionId);
    }
}

/// MM-199 (fixed), which was too strict: the client went from `x` to `y` under one ID of ours, and on to `z` under another, and gave us no new ID.
/// The server kept the ID `c` at `y`, so `c` was the current one there; at `z` it was refused.
pub proof fn lemma_moved_twice_rejects(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr, y: Addr, z: Addr)
    requires
        c == first_scid(a) && !we_retired(h, a, 0),
        one_id(h, a, z, y) && one_id(h, a, y, x),
        forall|n: int, w: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, w) ==> w == x || w == y,
    ensures
        cid_for(h, a, c, z),
{
    let s = seq![z, y, x];
    assert(id_chain(h, a, s) && s[0] == z && s.last() == x);
    let t = seq![z, y];
    assert(id_chain(h, a, t) && t[0] == z && t.last() == y);
}

/// The breach: `c` went to `x`, and the client's packets from `z` came under no ID that it used anywhere else.
pub proof fn lemma_linked_rejects(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr, z: Addr, n: int)
    requires
        0 <= n < a.len() && sent_with(h, a[n], c, x),
        x != z && c.len() > 0 && !twice_given(h, a, c),
        forall|y: Addr| y != z ==> !#[trigger] one_id(h, a, z, y),
    ensures
        !cid_for(h, a, c, z),
{
    if same_id(h, a, z, x) {
        let s = choose|s: Seq<Addr>| #[trigger] id_chain(h, a, s) && s[0] == z && s.last() == x;
        lemma_stays(h, a, s, z, s.len() - 1);
    }
}

/// A chain from an address that no link leaves stays there.
proof fn lemma_stays(h: Seq<Ev>, a: Seq<Act>, s: Seq<Addr>, z: Addr, i: int)
    requires
        id_chain(h, a, s) && s[0] == z,
        forall|y: Addr| y != z ==> !#[trigger] one_id(h, a, z, y),
        0 <= i < s.len(),
    ensures
        s[i] == z,
    decreases i,
{
    if i > 0 {
        lemma_stays(h, a, s, z, i - 1);
        assert(one_id(h, a, s[i - 1], s[i]));
    }
}

} // verus!
