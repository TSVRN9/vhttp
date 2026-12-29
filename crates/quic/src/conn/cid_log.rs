//! N9 (SCT-R10): the CIDs a call issues come from its random draws. `issued_g` mirrors `local_cids.issued()` (a ghost
//! field only `issue_cids` writes, so every other op's frame keeps it); `add_mark` counts the issued CIDs whose `Add`
//! a poll has taken and `od_add` holds the client's original DCID until its `Add` is polled. `wf` ties the log to
//! them (`v_cids_inv`): its `Add`s are `od_add` then the issued CIDs from `add_mark` on. So after a poll the log
//! holds no `Add`, and a call that grows `issued_g` only by its draws (`issued_from`) leaves `Add`s of those only,
//! no two alike (quinn's `new_cid`: each CID is a fresh random draw).
use vstd::prelude::*;
use super::*;
use crate::api_spec::conn_view::SpecConn;
use crate::datagram::SpecOutDatagram;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cid::tokens_of_key;
#[cfg(verus_keep_ghost)]
use crate::stateless::rfc_reset_token;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The CIDs of the `Add`s of `l`, in order.
pub open spec fn adds_of(l: Seq<CidUpdate>) -> Seq<Seq<u8>>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        match l.last() {
            CidUpdate::Add(v) => adds_of(l.drop_last()).push(v@),
            _ => adds_of(l.drop_last()),
        }
    }
}

/// The CIDs `issue_cids` can draw from `rand`: the first 8 bytes of each of its four 24-byte slices.
pub open spec fn rand_cids(rand: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(4, |m: int| rand.subrange(24 * m, 24 * m + 8))
}

/// Every NEW_CONNECTION_ID frame of `fs` gives a CID as it was drawn (`g`, by sequence number).
pub open spec fn frames_drawn(g: Seq<Seq<u8>>, fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> frame_drawn(g, #[trigger] fs[i])
}

pub open spec fn frame_drawn(g: Seq<Seq<u8>>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> seq < g.len() && g[seq as int] == cid
}

/// So does packet `p`, and a long header carries the first CID drawn.
pub open spec fn packet_drawn(g: Seq<Seq<u8>>, p: SpecOutPacket) -> bool {
    &&& p.kind is OneRtt || p.scid == g[0]
    &&& frames_drawn(g, p.frames)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# An
//# endpoint that does not support this feature MUST disable it, as
//# defined below.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# It is RECOMMENDED that endpoints set the spin bit to a random
//# value either chosen independently for each packet or chosen
//# independently for each connection ID.
/// The spin bit of a 1-RTT packet to the destination connection ID `dcid`, on a connection whose drawn bit is `bit`: one value per ID,
/// never the peer's.
pub open spec fn spin_for(bit: bool, dcid: Seq<u8>) -> bool {
    bit != (dcid.len() > 0 && dcid[0] & 1 == 1)
}

/// `spin_for`, run.
pub(super) fn spin_of(bit: bool, dcid: &[u8]) -> (r: bool)
    ensures
        r == spin_for(bit, dcid@),
{
    bit != (dcid.len() > 0 && dcid[0] & 1 == 1)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# Even when the spin bit is not disabled by
//# the administrator, endpoints MUST disable their use of the spin bit
//# for a random selection of at least one in every 16 network paths, or
//# for one in every 16 connection IDs,
/// Every 1-RTT packet of `log` has the spin bit its destination ID has on a connection whose drawn bit is `bit`.
#[verifier::opaque]
pub open spec fn log_spun(log: Seq<SpecOutDatagram>, bit: bool) -> bool {
    forall|i: int, j: int|
        0 <= i < log.len() && 0 <= j < log[i].packets.len() && (#[trigger] log[i].packets[j]).kind is OneRtt ==> log[i].packets[j].spin == spin_for(
            bit,
            log[i].packets[j].dcid,
        )
}

/// A datagram built with the bit, logged.
pub proof fn lemma_spun_push(log: Seq<SpecOutDatagram>, bit: bool, d: SpecOutDatagram)
    requires
        log_spun(log, bit),
        forall|j: int| 0 <= j < d.packets.len() && (#[trigger] d.packets[j]).kind is OneRtt ==> d.packets[j].spin == spin_for(bit, d.packets[j].dcid),
    ensures
        log_spun(log.push(d), bit),
{
    reveal(log_spun);
    assert forall|i: int, j: int| 0 <= i < log.push(d).len() && 0 <= j < log.push(d)[i].packets.len() && (#[trigger] log.push(d)[i].packets[j]).kind is OneRtt implies log.push(d)[i].packets[j].spin == spin_for(bit, log.push(d)[i].packets[j].dcid) by {
        if i < log.len() {
            assert(log.push(d)[i] == log[i]);
            assert(log[i].packets[j].kind is OneRtt);
        } else {
            assert(log.push(d)[i] == d);
            assert(d.packets[j].kind is OneRtt);
        }
    }
}

/// The spin bit drawn for a connection.
pub open spec fn rand_spin(rand: Seq<u8>) -> bool {
    rand[128] & 1 == 1
}

/// A step keeps the connection's drawn bit (drawn at `accept`), so every 1-RTT packet to one ID has one spin bit (`spin_for`).
pub open spec fn conn_spin_kept(o: SpecConn, n: SpecConn) -> bool {
    n.paths.spin == o.paths.spin
}

/// `i1` extends `i0` by CIDs of `ks` only.
pub open spec fn issued_from(i0: Seq<Seq<u8>>, i1: Seq<Seq<u8>>, ks: Seq<Seq<u8>>) -> bool {
    &&& i0.len() <= i1.len()
    &&& forall|j: int| 0 <= j < i0.len() ==> #[trigger] i1[j] == i0[j]
    &&& forall|j: int| i0.len() <= j < i1.len() ==> ks.contains(#[trigger] i1[j])
}

/// N9's step clause over the views: the CIDs issued grow by `ks`'s only.
/// Both ends keep N9's invariant, and no poll intervenes (the mark and the original DCID's entry are kept).
pub open spec fn conn_issued_by(o: SpecConn, n: SpecConn, ks: Seq<Seq<u8>>) -> bool {
    &&& v_cids_inv(o)
    &&& v_cids_inv(n)
    &&& issued_from(o.cids.issued_g, n.cids.issued_g, ks)
    &&& n.cids.add_mark == o.cids.add_mark
    &&& n.cids.od_add == o.cids.od_add
    // N11: no poll, so the routed CIDs and the clean mark kept.
    &&& n.cids.routed_g == o.cids.routed_g
    &&& n.cids.dirty_g == o.cids.dirty_g
    // The handshake deadline: accept's, never refreshed.
    &&& n.hs.hs_dl == o.hs.hs_dl
    &&& log_grown(o.v_out_log(), n.v_out_log())
    &&& crypto_step(o, n)
    &&& tokens_kept(o, n)
    // The client's tokens the shell's table holds for it: only the CID poll changes them.
    &&& n.cids.tokens_registered == o.cids.tokens_registered
}

/// The log of datagrams sent only grows.
pub open spec fn log_grown(o: Seq<SpecOutDatagram>, n: Seq<SpecOutDatagram>) -> bool {
    &&& o.len() <= n.len()
    &&& forall|i: int| 0 <= i < o.len() ==> #[trigger] n[i] == o[i]
}

/// N9's invariant over the view (`ConnApi::lemma_wf`'s `conn_inv`): the log's `Add`s are the original DCID's while
/// unpolled, then the issued CIDs a poll has not taken; the issued CIDs are distinct. And `reset_inv`.
pub open spec fn v_cids_inv(v: SpecConn) -> bool {
    &&& v.cids.add_mark <= v.cids.issued_g.len()
    &&& adds_of(v.cids.cid_updates) == v.cids.od_add + v.cids.issued_g.subrange(
        v.cids.add_mark as int,
        v.cids.issued_g.len() as int,
    )
    &&& v.cids.issued_g.no_duplicates()
    &&& v.cids.issued_g.len() <= crate::cid::ISSUE_CAP_LIFETIME
    &&& reset_inv(v)
}

/// What a Stateless Reset needs of a live connection: each issued CID's reset token is the one its CID has under the
/// connection's static key (stateless.rs), and, while every `Add` was fresh, the log leaves every CID issued routed, so
/// a CID the table does not route is no live connection's; and it leaves no other routed. The key is the one
/// the datagrams sent are checked against: each NEW_CONNECTION_ID frame carries its CID's token (`log_crypto`).
pub open spec fn reset_inv(v: SpecConn) -> bool {
    &&& tokens_of_key(v.cids.local_cids.reset_key_spec(), v.cids.local_cids.ever_spec())
    &&& v.tls_out.key == v.cids.local_cids.reset_key_spec()
    &&& v.cids.dirty_g == 0 && log_fresh(v.cids.routed_g, v.cids.cid_updates) ==> {
        &&& v.cids.issued_g == v.cids.local_cids.issued()
        &&& forall|i: int|
            0 <= i < v.cids.issued_g.len() ==> route_fold(v.cids.routed_g, v.cids.cid_updates).contains(
                #[trigger] v.cids.issued_g[i],
            )
        &&& first_used(v) ==> route_fold(v.cids.routed_g, v.cids.cid_updates).contains(v.hs.ids@.odcid)
        &&& super::cid_route::routed_ours(route_fold(v.cids.routed_g, v.cids.cid_updates), first_used(v), v.hs.ids@.odcid, v.cids.issued_g)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
// scope: Thus, a client MUST discard Initial keys when it first sends a Handshake packet and: the client's half; this is the server.
/// The client's first Destination Connection ID, which its Initial packets carry, still names the connection: no Handshake packet
/// was processed. An ended connection keeps it too, until its state is dropped.
pub open spec fn first_used(v: SpecConn) -> bool {
    v.spaces.recv_h.received_pns() == Set::<u64>::empty()
}

/// The client's first connection ID is the one it was, and in use as it was.
pub open spec fn first_same(o: SpecConn, n: SpecConn) -> bool {
    n.hs.ids@.odcid == o.hs.ids@.odcid && first_used(n) == first_used(o)
}

/// The client's transport parameters, once known, stand: what it lets us send starts from them (RFC 9000 §18.2).
pub open spec fn peer_tp_stands(o: SpecConn, n: SpecConn) -> bool {
    o.hs.peer_tp is Some ==> n.hs.peer_tp == o.hs.peer_tp
}

/// What every connection call keeps of the reset tokens: the static key, our transport parameters (the first CID's token
/// among them) and the client's, and that every datagram sent gave its CIDs their tokens (`log_crypto`).
pub open spec fn tokens_kept(o: SpecConn, n: SpecConn) -> bool {
    &&& n.cids.local_cids.reset_key_spec() == o.cids.local_cids.reset_key_spec()
    &&& n.hs.local_tp == o.hs.local_tp
    // the client's first connection IDs, source and destination, are the ones it began with (RFC 9000 §7.2), and so is the handshake's path
    &&& n.hs.ids == o.hs.ids
    &&& n.hs.hs_path == o.hs.hs_path
    &&& peer_tp_stands(o, n)
    &&& n.tls_out.key == o.tls_out.key
    &&& log_crypto(o.out_log, o.tls_out) ==> log_crypto(n.out_log, n.tls_out)
}

/// A call that sends nothing and hands on none of TLS's bytes: the datagrams sent, what they are checked against and our
/// transport parameters as they were.
pub open spec fn sent_same(o: SpecConn, n: SpecConn) -> bool {
    &&& n.out_log == o.out_log
    &&& n.tls_out == o.tls_out
    &&& n.hs.local_tp == o.hs.local_tp
    &&& n.hs.ids == o.hs.ids
    &&& n.hs.hs_path == o.hs.hs_path
}

/// A connection call keeps `reset_inv` and `tokens_kept`.
pub open spec fn reset_kept(o: SpecConn, n: SpecConn) -> bool {
    &&& tokens_kept(o, n)
    &&& reset_inv(o) ==> reset_inv(n)
}

/// `conn_cids_ran` keeps it.
pub proof fn lemma_cids_by_reset(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a, b, ks),
    ensures
        reset_kept(a, b),
{
}

/// A poll keeps it: the fold of the log over the routed CIDs becomes the routed CIDs.
pub proof fn lemma_poll_reset(o: SpecConn, n: SpecConn)
    requires
        n.cids.local_cids == o.cids.local_cids,
        n.hs.local_tp == o.hs.local_tp,
        n.hs.ids == o.hs.ids,
        n.hs.hs_path == o.hs.hs_path,
        peer_tp_stands(o, n),
        first_same(o, n),
        n.tls_out == o.tls_out,
        n.out_log == o.out_log,
        n.cids.issued_g == o.cids.issued_g,
        n.cids.cid_updates.len() == 0,
        n.cids.routed_g == route_fold(o.cids.routed_g, o.cids.cid_updates),
        n.cids.dirty_g == 0 ==> o.cids.dirty_g == 0 && log_fresh(o.cids.routed_g, o.cids.cid_updates),
    ensures
        reset_kept(o, n),
{
    assert(n.cids.cid_updates =~= Seq::<CidUpdate>::empty());
    super::cid_route::lemma_fold_empty(n.cids.routed_g);
}

/// A live connection whose log holds no `Add` has every CID it issued routed, and the client's first while that is in use.
pub proof fn lemma_reset_routed(v: SpecConn, x: Seq<u8>)
    requires
        reset_inv(v),
        v.cids.dirty_g == 0,
        forall|i: int| 0 <= i < v.cids.cid_updates.len() ==> !((#[trigger] v.cids.cid_updates[i]) is Add),
        v.cids.local_cids.issued().contains(x) || first_used(v) && x == v.hs.ids@.odcid,
    ensures
        v.cids.routed_g.contains(x),
{
    let l = v.cids.cid_updates;
    super::cid_route::lemma_fresh_intro(v.cids.routed_g, l);
    super::cid_route::lemma_fold_none(v.cids.routed_g, l);
    if v.cids.local_cids.issued().contains(x) {
        let i = choose|i: int| 0 <= i < v.cids.issued_g.len() && v.cids.issued_g[i] == x;
        assert(route_fold(v.cids.routed_g, l).contains(v.cids.issued_g[i]));
    }
}

/// ... and whose log moves no route has no other routed.
pub proof fn lemma_routed_ours(v: SpecConn, x: Seq<u8>)
    requires
        reset_inv(v),
        v.cids.dirty_g == 0,
        forall|i: int| 0 <= i < v.cids.cid_updates.len() ==> !((#[trigger] v.cids.cid_updates[i]) is Add) && !(v.cids.cid_updates[i] is Remove),
        v.cids.routed_g.contains(x),
    ensures
        v.cids.issued_g.contains(x) || first_used(v) && x == v.hs.ids@.odcid,
        v.cids.local_cids.wf() ==> v.cids.issued_g.len() <= u64::MAX,
{
    let l = v.cids.cid_updates;
    if v.cids.local_cids.wf() {
        v.cids.local_cids.lemma_wf();
    }
    super::cid_route::lemma_fresh_intro(v.cids.routed_g, l);
    super::cid_route::lemma_fold_still(v.cids.routed_g, l);
    reveal(super::cid_route::routed_ours);
}

/// A frame more, and it was drawn too.
pub proof fn lemma_drawn_push(g: Seq<Seq<u8>>, a: Seq<SpecFrame>, b: Seq<SpecFrame>, f: SpecFrame)
    requires
        a.len() + 1 == b.len(),
        b.last() == f,
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        frame_drawn(g, f),
    ensures
        frames_drawn(g, a) ==> frames_drawn(g, b),
{
    if frames_drawn(g, a) {
        assert forall|i: int| 0 <= i < b.len() implies frame_drawn(g, #[trigger] b[i]) by {
            if i < a.len() {
                assert(b[i] == a[i]);
            }
        }
    }
}

/// Path-challenge data (RFC 9000 §8.2.1): slice `j` of `rand`, the call's random input.
pub open spec fn rand_chal(rand: Seq<u8>, j: int) -> Seq<u8> {
    rand.subrange(96 + 8 * j, 104 + 8 * j)
}

/// No challenge was started on any path.
pub open spec fn chals_same(a: crate::path::Paths, b: crate::path::Paths) -> bool {
    forall|q: PathId| #[trigger] b.chals(q) == a.chals(q)
}

/// The challenges started from `a` to `b` are slices `u0..u1` of `rand`, no two of them the same slice.
#[verifier::opaque]
pub open spec fn chals_from(a: crate::path::Paths, b: crate::path::Paths, rand: Seq<u8>, u0: int, u1: int) -> bool {
    &&& u0 <= u1
    &&& forall|q: PathId| a.chals(q).is_prefix_of(#[trigger] b.chals(q))
    &&& forall|q: PathId, i: int|
        a.chals(q).len() <= i < b.chals(q).len() ==> {
            let e = #[trigger] b.chals(q)[i];
            u0 <= e.0 < u1 && e.1 == rand_chal(rand, e.0)
        }
    &&& forall|q: PathId, i: int, r: PathId, j: int|
        a.chals(q).len() <= i < b.chals(q).len() && a.chals(r).len() <= j < b.chals(r).len() && (#[trigger] b.chals(q)[i]).0
            == (#[trigger] b.chals(r)[j]).0 ==> q == r && i == j
}

pub proof fn lemma_chals_kept(a: crate::path::Paths, b: crate::path::Paths, rand: Seq<u8>, u: int)
    requires
        chals_same(a, b),
    ensures
        chals_from(a, b, rand, u, u),
{
    reveal(chals_from);
    assert forall|q: PathId| a.chals(q).is_prefix_of(#[trigger] b.chals(q)) by {
        assert(b.chals(q).take(a.chals(q).len() as int) =~= a.chals(q));
    }
}

/// `chals_from` composes: the slices of the two are apart.
pub proof fn lemma_chals_trans(a: crate::path::Paths, b: crate::path::Paths, c: crate::path::Paths, rand: Seq<u8>, u0: int, u1: int, u2: int)
    requires
        chals_from(a, b, rand, u0, u1),
        chals_from(b, c, rand, u1, u2),
    ensures
        chals_from(a, c, rand, u0, u2),
{
    reveal(chals_from);
    assert forall|q: PathId, i: int| 0 <= i < b.chals(q).len() implies #[trigger] c.chals(q)[i] == b.chals(q)[i] by {
        assert(b.chals(q).is_prefix_of(c.chals(q)));
        assert(c.chals(q).take(b.chals(q).len() as int)[i] == c.chals(q)[i]);
    }
    assert forall|q: PathId| a.chals(q).is_prefix_of(#[trigger] c.chals(q)) by {
        assert(a.chals(q).is_prefix_of(b.chals(q)) && b.chals(q).is_prefix_of(c.chals(q)));
        assert(c.chals(q).take(a.chals(q).len() as int) =~= a.chals(q)) by {
            assert forall|i: int| 0 <= i < a.chals(q).len() implies c.chals(q)[i] == a.chals(q)[i] by {
                assert(b.chals(q).take(a.chals(q).len() as int)[i] == b.chals(q)[i]);
            }
        }
    }
    assert forall|q: PathId, i: int| a.chals(q).len() <= i < c.chals(q).len() implies {
        let e = #[trigger] c.chals(q)[i];
        &&& u0 <= e.0 < u2 && e.1 == rand_chal(rand, e.0)
        &&& i < b.chals(q).len() <==> e.0 < u1
    } by {
        assert(b.chals(q).is_prefix_of(c.chals(q)));
        if i < b.chals(q).len() {
            assert(b.chals(q)[i] == c.chals(q)[i]);
        }
    }
    assert forall|q: PathId, i: int, r: PathId, j: int|
        a.chals(q).len() <= i < c.chals(q).len() && a.chals(r).len() <= j < c.chals(r).len() && (#[trigger] c.chals(q)[i]).0
            == (#[trigger] c.chals(r)[j]).0 implies q == r && i == j by {
        if c.chals(q)[i].0 < u1 {
            assert(b.chals(q)[i] == c.chals(q)[i] && b.chals(r)[j] == c.chals(r)[j]);
        }
    }
}

/// `chals_from` reads the logs alone, and a wider range of slices holds them too.
pub proof fn lemma_chals_ext(a: crate::path::Paths, b: crate::path::Paths, a2: crate::path::Paths, b2: crate::path::Paths, rand: Seq<u8>, u: int, u2: int)
    requires
        chals_from(a, b, rand, 0, u),
        chals_same(a, a2),
        chals_same(b, b2),
        u <= u2,
    ensures
        chals_from(a2, b2, rand, 0, u2),
{
    reveal(chals_from);
    assert forall|q: PathId| a2.chals(q).is_prefix_of(#[trigger] b2.chals(q)) by {
        assert(a2.chals(q) == a.chals(q) && b2.chals(q) == b.chals(q));
    }
    assert forall|q: PathId, i: int| a2.chals(q).len() <= i < b2.chals(q).len() implies {
        let e = #[trigger] b2.chals(q)[i];
        0 <= e.0 < u2 && e.1 == rand_chal(rand, e.0)
    } by {
        assert(a2.chals(q) == a.chals(q) && b2.chals(q) == b.chals(q));
        assert(b.chals(q)[i] == b2.chals(q)[i]);
    }
    assert forall|q: PathId, i: int, r: PathId, j: int|
        a2.chals(q).len() <= i < b2.chals(q).len() && a2.chals(r).len() <= j < b2.chals(r).len() && (#[trigger] b2.chals(q)[i]).0
            == (#[trigger] b2.chals(r)[j]).0 implies q == r && i == j by {
        assert(a2.chals(q) == a.chals(q) && b2.chals(q) == b.chals(q));
        assert(a2.chals(r) == a.chals(r) && b2.chals(r) == b.chals(r));
        assert(b.chals(q)[i].0 == b.chals(r)[j].0);
    }
}

/// One challenge started, slice `u` of `rand`, on path `q`.
pub proof fn lemma_chals_push(a: crate::path::Paths, b: crate::path::Paths, rand: Seq<u8>, u: int, q: PathId)
    requires
        b.chals(q) == a.chals(q).push((u, rand_chal(rand, u))),
        forall|r: PathId| r != q ==> #[trigger] b.chals(r) == a.chals(r),
    ensures
        chals_from(a, b, rand, u, u + 1),
        chals_all(a, b, u, u + 1),
{
    reveal(chals_from);
    assert forall|r: PathId| a.chals(r).is_prefix_of(#[trigger] b.chals(r)) by {
        assert(b.chals(r).take(a.chals(r).len() as int) =~= a.chals(r));
    }
    assert forall|s: int| u <= s < u + 1 implies #[trigger] chal_at(a, b, s) by {
        assert(b.chals(q)[a.chals(q).len() as int].0 == s);
    }
}

/// Slice `s` was spent: a challenge started from `a` to `b` has it.
pub open spec fn chal_at(a: crate::path::Paths, b: crate::path::Paths, s: int) -> bool {
    exists|q: PathId, i: int| a.chals(q).len() <= i < b.chals(q).len() && (#[trigger] b.chals(q)[i]).0 == s
}

/// Each of the slices `u0..u1` started a challenge: the count of them is not ahead of the validations.
pub open spec fn chals_all(a: crate::path::Paths, b: crate::path::Paths, u0: int, u1: int) -> bool {
    forall|s: int| u0 <= s < u1 ==> #[trigger] chal_at(a, b, s)
}

/// `chals_all` composes, the logs growing.
pub proof fn lemma_chals_all_trans(a: crate::path::Paths, b: crate::path::Paths, c: crate::path::Paths, u0: int, u1: int, u2: int)
    requires
        chals_all(a, b, u0, u1),
        chals_all(b, c, u1, u2),
        forall|q: PathId| a.chals(q).is_prefix_of(#[trigger] b.chals(q)),
        forall|q: PathId| b.chals(q).is_prefix_of(#[trigger] c.chals(q)),
    ensures
        chals_all(a, c, u0, u2),
{
    assert forall|s: int| u0 <= s < u2 implies #[trigger] chal_at(a, c, s) by {
        if s < u1 {
            assert(chal_at(a, b, s));
            let (q, i) = choose|q: PathId, i: int| a.chals(q).len() <= i < b.chals(q).len() && (#[trigger] b.chals(q)[i]).0 == s;
            assert(b.chals(q).is_prefix_of(c.chals(q)));
            assert(c.chals(q)[i] == b.chals(q)[i]);
        } else {
            assert(chal_at(b, c, s));
            let (q, i) = choose|q: PathId, i: int| b.chals(q).len() <= i < c.chals(q).len() && (#[trigger] c.chals(q)[i]).0 == s;
            assert(a.chals(q).is_prefix_of(b.chals(q)));
        }
    }
}

/// No slice, no challenge.
pub proof fn lemma_chals_none(a: crate::path::Paths, b: crate::path::Paths, rand: Seq<u8>, u: int)
    requires
        chals_from(a, b, rand, u, u),
    ensures
        chals_same(a, b),
{
    reveal(chals_from);
    assert forall|q: PathId| #[trigger] b.chals(q) == a.chals(q) by {
        assert(a.chals(q).is_prefix_of(b.chals(q)));
        if a.chals(q).len() < b.chals(q).len() {
            let e = b.chals(q)[a.chals(q).len() as int];
            assert(false);
        }
        assert(b.chals(q) =~= a.chals(q));
    }
}

/// `issued_from` composes.
pub proof fn lemma_issued_trans(i0: Seq<Seq<u8>>, i1: Seq<Seq<u8>>, i2: Seq<Seq<u8>>, ks: Seq<Seq<u8>>)
    requires
        issued_from(i0, i1, ks),
        issued_from(i1, i2, ks),
    ensures
        issued_from(i0, i2, ks),
{
    assert forall|j: int| i0.len() <= j < i2.len() implies ks.contains(#[trigger] i2[j]) by {
        if j < i1.len() {
            assert(i2[j] == i1[j]);
        }
    }
    assert forall|j: int| 0 <= j < i0.len() implies #[trigger] i2[j] == i0[j] by {
        assert(i2[j] == i1[j]);
    }
}

pub proof fn lemma_adds_push(l: Seq<CidUpdate>, u: CidUpdate)
    ensures
        adds_of(l.push(u)) == match u {
            CidUpdate::Add(v) => adds_of(l).push(v@),
            _ => adds_of(l),
        },
{
    assert(l.push(u).drop_last() =~= l);
}

/// The `Add`s of a prefix are a prefix of the `Add`s.
pub proof fn lemma_adds_prefix(l: Seq<CidUpdate>, m: int)
    requires
        0 <= m <= l.len(),
    ensures
        adds_of(l.take(m)).len() <= adds_of(l).len(),
        forall|a: int| 0 <= a < adds_of(l.take(m)).len() ==> #[trigger] adds_of(l.take(m))[a] == adds_of(l)[a],
    decreases l.len(),
{
    if m < l.len() {
        let p = l.drop_last();
        assert(l.take(m) =~= p.take(m));
        lemma_adds_prefix(p, m);
        assert(l.take(l.len() - 1) =~= p);
        lemma_adds_push(p, l.last());
        assert(p.push(l.last()) =~= l);
    } else {
        assert(l.take(m) =~= l);
    }
}

/// The `Add` at `i` is `adds_of`'s entry at the count of `Add`s before it.
pub proof fn lemma_adds_at(l: Seq<CidUpdate>, i: int)
    requires
        0 <= i < l.len(),
        l[i] is Add,
    ensures
        adds_of(l.take(i)).len() < adds_of(l.take(i + 1)).len(),
        adds_of(l.take(i + 1)).len() <= adds_of(l).len(),
        adds_of(l)[adds_of(l.take(i)).len() as int] == l[i]->Add_0@,
{
    let t = l.take(i + 1);
    assert(t.drop_last() =~= l.take(i));
    assert(t.last() == l[i]);
    lemma_adds_push(l.take(i), l[i]);
    assert(l.take(i).push(l[i]) =~= t);
    lemma_adds_prefix(l, i + 1);
    let a = adds_of(l.take(i)).len() as int;
    assert(adds_of(t)[a] == l[i]->Add_0@);
    assert(adds_of(l.take(i + 1))[a] == adds_of(l)[a]);
}

/// What the invariant gives the consumer: a log with no `Add`s has none in `adds_of`, and the `Add`s of a log
/// whose `adds_of` lies in `ks` without repeats are `ks`'s, no two alike.
pub proof fn lemma_adds_none(l: Seq<CidUpdate>)
    requires
        forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add),
    ensures
        adds_of(l).len() == 0,
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies !((#[trigger] p[i]) is Add) by {
            assert(p[i] == l[i]);
        }
        lemma_adds_none(p);
        assert(!(l[l.len() - 1] is Add));
    }
}

pub proof fn lemma_adds_in(l: Seq<CidUpdate>, ks: Seq<Seq<u8>>)
    requires
        forall|a: int| 0 <= a < adds_of(l).len() ==> ks.contains(#[trigger] adds_of(l)[a]),
        adds_of(l).no_duplicates(),
    ensures
        forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add ==> ks.contains(l[i]->Add_0@),
        forall|i: int, j: int|
            0 <= i < j < l.len() && (#[trigger] l[i]) is Add && (#[trigger] l[j]) is Add ==> l[i]->Add_0@
                != l[j]->Add_0@,
{
    assert forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add implies ks.contains(l[i]->Add_0@) by {
        lemma_adds_at(l, i);
    }
    assert forall|i: int, j: int|
        0 <= i < j < l.len() && (#[trigger] l[i]) is Add && (#[trigger] l[j]) is Add implies l[i]->Add_0@
        != l[j]->Add_0@ by {
        lemma_adds_at(l, i);
        lemma_adds_at(l, j);
        lemma_adds_prefix(l.take(j), i + 1);
        assert(l.take(j).take(i + 1) =~= l.take(i + 1));
        assert(adds_of(l.take(i + 1)).len() <= adds_of(l.take(j)).len());
    }
}

/// The `Add` at `a` of `adds_of(l)` is an entry of `l`.
pub proof fn lemma_adds_exists(l: Seq<CidUpdate>, a: int)
    requires
        0 <= a < adds_of(l).len(),
    ensures
        exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add && l[i]->Add_0@ == adds_of(l)[a],
    decreases l.len(),
{
    let p = l.drop_last();
    lemma_adds_push(p, l.last());
    assert(p.push(l.last()) =~= l);
    if a < adds_of(p).len() {
        lemma_adds_exists(p, a);
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]) is Add && p[i]->Add_0@ == adds_of(p)[a];
        assert(l[i] == p[i]);
    } else {
        assert(l[l.len() - 1] is Add);
    }
}

/// N9 at `accept` (ConnApi::accept, apart from `conn_step_accept`, whose witness keeps no log): the one CID issued is
/// the draw's first; none polled; the client's original DCID's `Add` waits.
pub open spec fn conn_accept_cids(first: SpecPlain, rand: Seq<u8>, c: SpecConn) -> bool {
    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
    //# Even when the spin bit is not disabled by
    //# the administrator, endpoints MUST disable their use of the spin bit
    //# for a random selection of at least one in every 16 network paths, or
    //# for one in every 16 connection IDs,
    // The connection's bit is the draw, never the client's: the steps keep it (`conn_spin_kept`).
    &&& c.paths.spin == rand_spin(rand)
    &&& c.cids.issued_g == seq![rand.subrange(0, 8)]
    &&& c.cids.add_mark == 0
    &&& c.cids.od_add == seq![first.dcid]
    // N11: nothing routed yet, the log fresh so far.
    &&& c.cids.routed_g == Set::<Seq<u8>>::empty()
    &&& c.cids.dirty_g == 0
    // The client gave no reset token yet, so the route table holds none.
    &&& c.cids.tokens_registered.len() == 0
    // Its reset tokens' static key is the caller's, and the transport parameter's token is made with it, for the
    // connection ID the parameters name as ours.
    &&& c.cids.local_cids.reset_key_spec() == rand.subrange(8, 24)
    &&& c.tls_out.key == rand.subrange(8, 24)
    &&& c.hs.local_tp@.initial_source_connection_id == Some(rand.subrange(0, 8))
    &&& c.hs.local_tp@.stateless_reset_token == Some(rfc_reset_token(rand.subrange(8, 24), rand.subrange(0, 8)))
    // The witness is a connection that ended, so this too is apart from the step.
    &&& c.v_phase_spec() is Open
}

/// The handshake connection ID alone issued, and its `Add` polled (the satisfiability witnesses').
pub open spec fn n9_polled(v: SpecConn) -> bool {
    &&& v.cids.issued_g.len() == 1
    &&& v.cids.add_mark == 1
    &&& v.cids.od_add.len() == 0
    &&& v.cids.routed_g == Set::<Seq<u8>>::empty()
    &&& v.cids.dirty_g > 0
    &&& tokens_of_key(v.cids.local_cids.reset_key_spec(), v.cids.local_cids.ever_spec())
    &&& v.tls_out.key == v.cids.local_cids.reset_key_spec()
}

/// N9's invariant on such a view with no update waiting.
pub proof fn lemma_cids_inv_polled(v: SpecConn)
    requires
        v.cids.cid_updates.len() == 0,
        n9_polled(v),
    ensures
        v_cids_inv(v),
{
    assert(v.cids.od_add + v.cids.issued_g.subrange(1, 1) =~= Seq::<Seq<u8>>::empty());
    assert(adds_of(v.cids.cid_updates) =~= Seq::<Seq<u8>>::empty());
}

/// N9's fields as an op that issues nothing and polls nothing leaves them, and the handshake deadline, which no op
/// moves; what `accept` fixes for the reset tokens, which the datagrams sent keep; and the log of datagrams sent, which only grows.
pub open spec fn cids_same(o: SpecConn, n: SpecConn) -> bool {
    &&& n.cids.cid_updates == o.cids.cid_updates
    &&& n.cids.issued_g == o.cids.issued_g
    &&& n.cids.add_mark == o.cids.add_mark
    &&& n.cids.od_add == o.cids.od_add
    &&& n.cids.routed_g == o.cids.routed_g
    &&& n.cids.dirty_g == o.cids.dirty_g
    &&& n.hs.hs_dl == o.hs.hs_dl
    &&& log_grown(o.v_out_log(), n.v_out_log())
    &&& crypto_step(o, n)
    &&& n.cids.local_cids.ever_spec() == o.cids.local_cids.ever_spec()
    // nor which of them are in use, nor whether another draw is due
    &&& n.cids.local_cids.active_spec() == o.cids.local_cids.active_spec()
    &&& n.redraw_at == o.redraw_at
    &&& tokens_kept(o, n)
    // The client's tokens the shell's table holds for it: only the CID poll changes them.
    &&& n.cids.tokens_registered == o.cids.tokens_registered
    &&& first_same(o, n)
}

/// `cids_same`, the recorded close and the ground of a silent one (carried here so the glue's relations bring them to the
/// server's slots). Not `on_timeout`'s nor `poll_transmit`'s, whose grounds are others (`v_timed_out`, `conn_tx_ended`).
pub open spec fn cids_kept(o: SpecConn, n: SpecConn) -> bool {
    &&& cids_same(o, n)
    &&& super::conn_why_kept(o, n)
    &&& super::conn_rx_ended(o, n)
    // RFC 9000 §5.1.1: nor is an ID left short with no redraw armed (`conn_cids_by`; `on_timeout`, which may, claims `conn_cids_ran`).
    &&& crate::api_spec::conn_paths::v_armed_kept(o, n)
    &&& crate::api_spec::conn_paths::v_due_kept(o, n)
}

/// N9's step for a run of connection calls with no poll among them: N9's fields kept, or the CIDs issued grown by
/// `ks`'s only (`conn_issued_by`), and the recorded close kept. Transitive (`lemma_cids_by_trans`); the clause the glue's relations carry.
pub open spec fn conn_cids_by(o: SpecConn, n: SpecConn, ks: Seq<Seq<u8>>) -> bool {
    cids_kept(o, n) || conn_issued_by(o, n, ks) && super::conn_why_kept(o, n) && super::conn_rx_ended(o, n)
        && crate::api_spec::conn_paths::v_armed_kept(o, n) && crate::api_spec::conn_paths::v_due_kept(o, n)
}

/// `conn_cids_by` less the ground of a silent close: what a call that `on_timeout` or `poll_transmit` may end keeps too.
pub open spec fn conn_cids_ran(o: SpecConn, n: SpecConn, ks: Seq<Seq<u8>>) -> bool {
    &&& super::conn_why_kept(o, n)
    &&& conn_issued_by(o, n, ks) || cids_same(o, n)
}

/// `conn_cids_ran` composes.
pub proof fn lemma_cids_ran_trans(a: SpecConn, b: SpecConn, c: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a, b, ks),
        conn_cids_ran(b, c, ks),
    ensures
        conn_cids_ran(a, c, ks),
{
    super::lemma_idle_trans(a, b, c);
    if conn_issued_by(a, b, ks) && conn_issued_by(b, c, ks) {
        lemma_issued_trans(a.cids.issued_g, b.cids.issued_g, c.cids.issued_g, ks);
    }
}

/// Draws that are all IDs the connection issued before (`LocalCids::issue` refuses each) issue nothing.
pub proof fn lemma_cids_ran_own(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a, b, ks),
        forall|k: Seq<u8>| #[trigger] ks.contains(k) ==> a.cids.issued_g.contains(k),
    ensures
        conn_cids_ran(a, b, Seq::empty()),
{
    if conn_issued_by(a, b, ks) {
        let (g0, g1) = (a.cids.issued_g, b.cids.issued_g);
        if g0.len() < g1.len() {
            let j = g0.len() as int;
            assert(ks.contains(g1[j]));
            let i = choose|i: int| 0 <= i < g0.len() && g0[i] == g1[j];
            assert(g1[i] == g0[i]);
            assert(false);
        }
        assert(conn_issued_by(a, b, Seq::empty()));
    }
}

/// The consumer's form (the shell's `issues_from`): from a log without `Add`s, every `Add` left is one of `ks`, no two
/// alike when `ks` has no repeats.
pub open spec fn log_issues(l0: Seq<CidUpdate>, l1: Seq<CidUpdate>, ks: Seq<Seq<u8>>) -> bool {
    (forall|i: int| 0 <= i < l0.len() ==> !((#[trigger] l0[i]) is Add)) ==> {
        &&& forall|i: int| 0 <= i < l1.len() && (#[trigger] l1[i]) is Add ==> ks.contains(l1[i]->Add_0@)
        &&& ks.no_duplicates() ==> forall|i: int, j: int|
            0 <= i < j < l1.len() && (#[trigger] l1[i]) is Add && (#[trigger] l1[j]) is Add ==> l1[i]->Add_0@
                != l1[j]->Add_0@
    }
}

/// `conn_cids_by` composes.
pub proof fn lemma_cids_by_trans(a: SpecConn, b: SpecConn, c: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_by(a, b, ks),
        conn_cids_by(b, c, ks),
    ensures
        conn_cids_by(a, c, ks),
{
    super::lemma_idle_trans(a, b, c);
    if conn_issued_by(a, b, ks) && conn_issued_by(b, c, ks) {
        lemma_issued_trans(a.cids.issued_g, b.cids.issued_g, c.cids.issued_g, ks);
    }
}

/// `conn_cids_by` for `ks` holds for any `ks2` holding `ks`'s CIDs.
pub proof fn lemma_cids_by_mono(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>, ks2: Seq<Seq<u8>>)
    requires
        conn_cids_by(a, b, ks),
        forall|x: Seq<u8>| ks.contains(x) ==> ks2.contains(x),
    ensures
        conn_cids_by(a, b, ks2),
{
}

/// What `conn_cids_by` gives the consumer, over the logs.
pub proof fn lemma_cids_by_log(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a, b, ks),
    ensures
        log_issues(a.cids.cid_updates, b.cids.cid_updates, ks),
{
    let l0 = a.cids.cid_updates;
    let l1 = b.cids.cid_updates;
    if forall|i: int| 0 <= i < l0.len() ==> !((#[trigger] l0[i]) is Add) {
        if conn_issued_by(a, b, ks) {
            lemma_adds_none(l0);
            let g0 = a.cids.issued_g;
            let g1 = b.cids.issued_g;
            let m = a.cids.add_mark as int;
            assert(a.cids.od_add.len() == 0 && g0.subrange(m, g0.len() as int).len() == 0);
            assert(a.cids.od_add + g1.subrange(m, g1.len() as int) =~= g1.subrange(m, g1.len() as int));
            let t = adds_of(l1);
            assert(t =~= g1.subrange(m, g1.len() as int));
            assert forall|x: int| 0 <= x < t.len() implies ks.contains(#[trigger] t[x]) by {
                assert(t[x] == g1[m + x]);
            }
            assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
                assert(t[x] == g1[m + x] && t[y] == g1[m + y]);
            }
            lemma_adds_in(l1, ks);
        }
    }
}

impl Connection {
    /// `conn_ids_kept` of the connection.
    pub(super) open(super) spec fn ids_kept(o: Connection, c: Connection) -> bool {
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
        &&& c.local_cids.active_spec() == o.local_cids.active_spec() && c.local_cids.ever_spec() == o.local_cids.ever_spec()
        &&& peer_ids_held(o.peer_cids, c.peer_cids)
    }

    /// `conn_ids_left` of the connection.
    pub(super) open(super) spec fn ids_left(o: Connection, c: Connection) -> bool {
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
        &&& c.local_cids.active_spec() == o.local_cids.active_spec() && c.local_cids.ever_spec() == o.local_cids.ever_spec()
        &&& peer_ids_left(o.peer_cids, c.peer_cids)
        &&& rets_kept(o.peer_cids, c.peer_cids)
    }

    /// N9: the CIDs issued, in order.
    pub open(super) spec fn issued_g_spec(&self) -> Seq<Seq<u8>> {
        self.issued_g@
    }

    /// N9: how many issued CIDs a poll has taken.
    pub open(super) spec fn add_mark_spec(&self) -> nat {
        self.add_mark@
    }

    /// N9: the original DCID while its `Add` is unpolled.
    pub open(super) spec fn od_add_spec(&self) -> Seq<Seq<u8>> {
        self.od_add@
    }

    /// N9's ghost fields kept: no CID issued, none polled; and the handshake deadline.
    pub(super) open(super) spec fn n9_kept(o: Connection, c: Connection) -> bool {
        &&& Connection::n9_tx(o, c)
        &&& rets_kept(o.peer_cids, c.peer_cids)
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
    }

    /// `n9_kept` of a send, which may send a NEW_CONNECTION_ID.
    pub(super) open(super) spec fn n9_tx(o: Connection, c: Connection) -> bool {
        &&& Connection::n9_marks(o, c)
        &&& peer_ids_same(o.peer_cids, c.peer_cids)
        // Of an ID in use.
        &&& crate::cid::ids_stale(c.local_cids.sent_spec(), c.local_cids.active_spec()) == crate::cid::ids_stale(o.local_cids.sent_spec(), o.local_cids.active_spec())
    }

    /// N9's ghost fields alone.
    pub(super) open(super) spec fn n9_marks(o: Connection, c: Connection) -> bool {
        &&& c.issued_g == o.issued_g
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
        &&& c.routed_g == o.routed_g
        &&& c.tokens_registered == o.tokens_registered
        &&& c.dirty_g == o.dirty_g
        &&& c.hs_dl == o.hs_dl
        &&& c.spin == o.spin
        &&& chals_same(o.paths, c.paths)
        &&& c.chal_used == o.chal_used
        &&& c.local_cids.reset_key_spec() == o.local_cids.reset_key_spec()
        &&& c.local_cids.ever_spec() == o.local_cids.ever_spec()
        &&& c.local_cids.active_spec() == o.local_cids.active_spec()
    }

    /// `n9_drawn` of an op that issues no connection ID: every one but the timer's (`issue_cids`).
    pub(super) open(super) spec fn n9_from(o: Connection, c: Connection, rand: Seq<u8>) -> bool {
        &&& Connection::n9_drawn(o, c, rand)
        &&& c.issued_g == o.issued_g
    }

    /// N9 inside an op: the CIDs issued and the challenges started are draws of `rand` only, none polled; the spin bit is
    /// kept.
    pub(super) open(super) spec fn n9_drawn(o: Connection, c: Connection, rand: Seq<u8>) -> bool {
        &&& issued_from(o.issued_g@, c.issued_g@, rand_cids(rand))
        &&& chals_same(o.paths, c.paths) && c.chal_used == o.chal_used || chals_from(o.paths, c.paths, rand, o.chal_used as int, c.chal_used as int)
        &&& chals_all(o.paths, c.paths, o.chal_used as int, c.chal_used as int)
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
        &&& c.routed_g == o.routed_g
        &&& c.tokens_registered == o.tokens_registered
        &&& c.dirty_g == o.dirty_g
        &&& c.hs_dl == o.hs_dl
        &&& c.spin == o.spin
        &&& c.local_cids.reset_key_spec() == o.local_cids.reset_key_spec()
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
    }

    /// `n9_from` over a call that starts its count of challenge slices afresh.
    pub(super) open(super) spec fn n9_op(o: Connection, c: Connection, rand: Seq<u8>) -> bool {
        Connection::n9_from(Connection { chal_used: 0, ..o }, c, rand)
    }

    /// `n9_from` over one pass of a datagram: the first starts the count afresh.
    pub(super) open(super) spec fn n9_in(o: Connection, c: Connection, rand: Seq<u8>, first: bool) -> bool {
        if first {
            Connection::n9_op(o, c, rand)
        } else {
            Connection::n9_from(o, c, rand)
        }
    }

    /// Nothing drawn.
    pub(super) proof fn lemma_n9_kept_from(o: Connection, c: Connection, rand: Seq<u8>)
        requires
            Connection::n9_kept(o, c),
        ensures
            Connection::n9_from(o, c, rand),
    {
        assert(issued_from(o.issued_g@, c.issued_g@, rand_cids(rand)));
    }

    /// `n9_from` composes (either step may be `n9_kept`).
    pub(super) proof fn lemma_n9_trans(a: Connection, b: Connection, c: Connection, rand: Seq<u8>)
        requires
            Connection::n9_drawn(a, b, rand) || Connection::n9_kept(a, b),
            Connection::n9_drawn(b, c, rand) || Connection::n9_kept(b, c),
        ensures
            Connection::n9_drawn(a, c, rand),
            (Connection::n9_from(a, b, rand) || Connection::n9_kept(a, b)) && (Connection::n9_from(b, c, rand) || Connection::n9_kept(b, c))
                ==> Connection::n9_from(a, c, rand),
    {
        let ks = rand_cids(rand);
        if chals_same(a.paths, b.paths) && b.chal_used == a.chal_used {
            lemma_chals_kept(a.paths, b.paths, rand, a.chal_used as int);
        }
        if chals_same(b.paths, c.paths) && c.chal_used == b.chal_used {
            lemma_chals_kept(b.paths, c.paths, rand, b.chal_used as int);
        }
        lemma_chals_trans(a.paths, b.paths, c.paths, rand, a.chal_used as int, b.chal_used as int, c.chal_used as int);
        reveal(chals_from);
        lemma_chals_all_trans(a.paths, b.paths, c.paths, a.chal_used as int, b.chal_used as int, c.chal_used as int);
        if Connection::n9_kept(a, b) {
            assert(issued_from(a.issued_g@, b.issued_g@, ks));
        }
        if Connection::n9_kept(b, c) {
            assert(issued_from(b.issued_g@, c.issued_g@, ks));
        }
        lemma_issued_trans(a.issued_g@, b.issued_g@, c.issued_g@, ks);
    }

    /// `conn_issued_by` from the fields, for an op that keeps `wf` and the poll marks.
    pub(super) proof fn lemma_issued_by_fields(c0: Connection, c1: Connection, rand: Seq<u8>)
        requires
            c0.wf(),
            c1.wf(),
            Connection::n9_drawn(c0, c1, rand),
            c1.out_log() == c0.out_log(),
            c1.written_same(c0),
            c1.local_tp == c0.local_tp,
            c1.ids == c0.ids,
            c1.hs_path == c0.hs_path,
            peer_tp_stands(c0.view_spec(), c1.view_spec()),
        ensures
            conn_issued_by(c0.view_spec(), c1.view_spec(), rand_cids(rand)),
    {
        c0.lemma_cids_inv();
        c1.lemma_cids_inv();
        super::bridge::lemma_bridge_out_log();
        Connection::lemma_crypto_step(c0, c1);
    }

    /// A call that used no slice started no challenge.
    pub(super) proof fn lemma_op_chals_kept(c0: Connection, c1: Connection, rand: Seq<u8>)
        requires
            Connection::n9_drawn(c0, c1, rand),
            c1.chal_used == c0.chal_used,
        ensures
            conn_chals_kept(c0.view_spec(), c1.view_spec()),
    {
        if !chals_same(c0.paths, c1.paths) {
            lemma_chals_none(c0.paths, c1.paths, rand, c0.chal_used as int);
        }
    }

    /// `lemma_issued_by_fields` for one pass over a datagram.
    pub(super) proof fn lemma_op_fields(c0: Connection, c1: Connection, rand: Seq<u8>, first: bool)
        requires
            c0.wf(),
            c1.wf(),
            Connection::n9_in(c0, c1, rand, first),
            c1.out_log() == c0.out_log(),
            c1.written_same(c0),
            c1.local_tp == c0.local_tp,
            c1.ids == c0.ids,
            c1.hs_path == c0.hs_path,
            peer_tp_stands(c0.view_spec(), c1.view_spec()),
        ensures
            conn_issued_by(c0.view_spec(), c1.view_spec(), rand_cids(rand)),
            crate::api_spec::conn_paths::conn_chals_in(c0.view_spec(), c1.view_spec(), rand, first),
            conn_spin_kept(c0.view_spec(), c1.view_spec()),
    {
        c0.lemma_cids_inv();
        c1.lemma_cids_inv();
        super::bridge::lemma_bridge_out_log();
        Connection::lemma_crypto_step(c0, c1);
        reveal(parts::wf_parts);
        let u = if first { 0 } else { c0.chal_used };
        if chals_same(c0.paths, c1.paths) && c1.chal_used == u {
            lemma_chals_kept(c0.paths, c1.paths, rand, u as int);
        }
    }

    /// `conn_ids_kept` from the fields.
    pub(super) proof fn lemma_ids_fields(c0: Connection, c1: Connection, ks: Seq<Seq<u8>>)
        requires
            c0.wf(),
            c1.wf(),
            issued_from(c0.issued_g@, c1.issued_g@, ks),
            c1.local_cids.sent_spec() == c0.local_cids.sent_spec(),
            crate::cid::ids_stay(c0.local_cids, c1.local_cids),
            peer_ids_held(c0.peer_cids, c1.peer_cids),
            crate::api_spec::conn_marks::local_marks(c0.local_cids, c1.local_cids),
        ensures
            conn_ids_kept(c0.view_spec(), c1.view_spec()),
    {
        c0.lemma_rx_ok();
    }

    /// `wf` of both records of connection IDs and of the CRYPTO streams, over the view.
    pub proof fn lemma_rx_ok(&self)
        requires
            self.wf(),
        ensures
            conn_cids_ok(self.view_spec()),
            conn_crx_ok(self.view_spec()),
            // Completion discarded both handshake levels (RFC 9001 §4.9).
            self.view_spec().live.complete ==> !self.view_spec().live.live_i && !self.view_spec().live.live_h,
    {
        reveal(crate::crx::crx_ok);
        reveal(parts::wf_parts);
        reveal(parts::wf_cidq);
        self.local_cids.lemma_wf();
        assert(crate::api_spec::refusals::recs_plain(self.view_spec())) by {
            reveal(crate::api_spec::refusals::recs_plain);
            super::bridge::lemma_bridge_recv();
            super::bridge::lemma_bridge_phase_spec();
            assert forall|k: PacketKind| crate::api_spec::refusals::in_use(self.view_spec(), k) && self.phase_spec() is Open implies
                crate::api_spec::refusals::rec_plain(#[trigger] self.view_spec().v_recv(k)) by {
                assert(self.view_spec().v_recv(k) == self.recv(k));
                crate::api_spec::refusals::lemma_plain(self.recv(k));
            }
        }
    }

    /// `wf` gives N9's view invariant.
    pub proof fn lemma_cids_inv(&self)
        requires
            self.wf(),
        ensures
            v_cids_inv(self.view_spec()),
            log_crypto(self.view_spec().out_log, self.view_spec().tls_out),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_cidq);
        reveal(parts::wf_written);
        assert(self.wf_written());
        self.local_cids.lemma_wf();
        let g = self.issued_g@;
        if self.dirty_g@ == 0 && log_fresh(self.routed_g@, self.cid_updates@) {
            super::cid_route::lemma_issued_routed(self.routed_g@, true, self.cid_updates@, self.od_used(), self.ids@.odcid, g);
        }
        assert forall|i: int, j: int| 0 <= i < g.len() && 0 <= j < g.len() && i != j implies g[i] != g[j] by {
            if i < j {
                assert(self.local_cids.issued()[i] != self.local_cids.issued()[j]);
            } else {
                assert(self.local_cids.issued()[j] != self.local_cids.issued()[i]);
            }
        }
    }
}

} // verus!
