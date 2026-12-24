//! B. The wire, received side: which packets may be opened, and how (`opened_ok`, `refused_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::kp_bit;
#[allow(unused_imports)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[allow(unused_imports)]
use quic::datagram::SpecPlain;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
#[allow(unused_imports)]
use quic::header::SpecHeader;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_unprotect;
#[allow(unused_imports)]
use quic::payload::PacketKind;

verus! {

/// A connection ID of ours: the client's first choice, the one our long headers carry, or one we issued.
pub open spec fn ours(h: Seq<Ev>, l: Life, a: Seq<Act>, c: Seq<u8>) -> bool {
    c == l.odcid || issued_to(h, a, c)
}

/// We gave the client the connection ID `c`.
pub open spec fn issued_to(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>) -> bool {
    ||| exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt)
            && a[i]->Sent_ps[j].scid == c
    ||| exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
        cid,
        ..
    } && cid == c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
//# If
//# the packet has a non-zero-length Destination Connection ID
//# corresponding to an existing connection, QUIC processes that packet
//# accordingly.
/// `c` is an ID connection `l` drew for itself (`l.ids`), whether or not the client was told of it yet.
pub open spec fn issued_id(h: Seq<Ev>, l: Life, c: Seq<u8>) -> bool {
    exists|n: u64, o: int| l.ids.contains_key(n) && #[trigger] drawn_at(h, h.len() as int, Use::Id, c, l.ids[n].0, o)
}

/// `c` is an ID of ours the client may still use after `a`: its first choice until the Initial keys go, and the others
/// until it retires them.
pub open spec fn in_use(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: Seq<u8>) -> bool {
    c == l.odcid && !discarded(h, cfg, l, a, PacketKind::Initial) || given_in_use(h, a, c)
}

/// `c` is an ID we gave the client, in our long headers or a NEW_CONNECTION_ID frame, and it did not retire it.
pub open spec fn given_in_use(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>) -> bool {
    let g = frames_in(h, a);
    ||| times_in(g, SpecFrame::RetireConnectionId(0)) == 0 && exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt)
            && a[i]->Sent_ps[j].scid == c
    ||| exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
        seq,
        cid,
        ..
    } && cid == c && times_in(g, SpecFrame::RetireConnectionId(seq)) == 0)
}

/// `c` names the connection `l` when `h[at]` is received: at the clock read before it, or since if the connection
/// began after that. A connection whose state is gone, though it went in this very turn, has no name.
pub open spec fn names(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, c: Seq<u8>) -> bool {
    names_first(h, cfg, l, at, c) || names_given(h, l, at, c)
}

/// `c` is the client's own first choice, which names the connection from its birth until the Initial keys go.
pub open spec fn names_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, c: Seq<u8>) -> bool {
    !gone_by(l, at) && c == l.odcid && match until_tick(l, tick_of(h, at)) {
        Some(a) => !discarded(h, cfg, l, a, PacketKind::Initial),
        None => tick_of(h, at) < born(l) < at,
    }
}

/// `c` is an ID we gave the client before `h[at]`; what the connection gave later named nothing yet.
pub open spec fn names_given(h: Seq<Ev>, l: Life, at: int, c: Seq<u8>) -> bool {
    !gone_by(l, at) && match until_tick(l, tick_of(h, at)) {
        Some(a) => given_in_use(h, a, c),
        None => tick_of(h, at) < born(l) < at && issued_to(h, acts_before(l, at), c),
    }
}

/// The Destination Connection ID a datagram names.
pub open spec fn dcid_of(d: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_header(d, quic::cid::LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { dcid, .. }) => Some(dcid),
        Some(SpecHeader::Short { dcid, .. }) => Some(dcid),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Using the Length field, a sender can coalesce multiple QUIC packets
//# into one UDP datagram.
/// The offset of the packet after the one at `off`.
pub open spec fn packet_after(d: Seq<u8>, off: nat) -> nat {
    match rfc_header(d.skip(off as int), quic::cid::LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { packet_end, .. }) if packet_end > 0 => off + packet_end,
        _ => d.len(),
    }
}

/// `off` is where packet `n` of `d` begins.
pub open spec fn nth_off(d: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        packet_after(d, nth_off(d, (n - 1) as nat))
    }
}

pub open spec fn packet_at(d: Seq<u8>, off: nat) -> bool {
    off < d.len() && exists|n: nat| #[trigger] nth_off(d, n) == off
}

/// The largest packet number of `k` opened (RFC 9000 A.3).
pub open spec fn largest_opened(a: Seq<Act>, k: PacketKind) -> Option<u64>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        let r = largest_opened(a.drop_last(), k);
        match a.last() {
            Act::Opened { p, .. } if p.kind == k && (r matches Some(m) ==> m < p.pn) => Some(p.pn),
            _ => r,
        }
    }
}

pub open spec fn was_opened(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn)
}

/// When packet `pn` of `k` was opened.
pub open spec fn opened_time(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Opened { p, .. } if p.kind == k && p.pn == pn => time_of(h, a),
            _ => opened_time(h, a.drop_last(), k, pn),
        }
    }
}

/// RFC 9001 §5.3 to §5.5 applied to the packet at `off` of `d`, with the keys of kind `k` and generation `g`.
pub open spec fn unprotected(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    lg: Option<u64>) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    rfc_unprotect(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }),
        Seq::new(3, |i: int| lg),
    )
}

/// What both kinds of received packet need: the datagram was received, the packet begins at `off`, the acts since its
/// datagram was taken up (`seen`) are that datagram's and of its turn, so what was done in earlier turns has been done: keys of its kind may be used, and it is not a replay.
pub open spec fn taken_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv
    &&& packet_at(ev_data(h[at]), off)
    &&& seen <= a.len()
    &&& forall|i: int| seen <= i < a.len() ==> !((#[trigger] a[i]) is Tick) && (a[i] matches Act::Opened { at: b, .. } ==> b == at)
    &&& p.dcid == l.odcid || issued_id(h, l, p.dcid)
    &&& !discarded(h, cfg, l, a.take(seen as int), p.kind)
    &&& !was_opened(a, p.kind, p.pn)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
    //# A server MUST discard an Initial packet that is carried in a UDP
    //# datagram with a payload that is smaller than the smallest allowed
    //# maximum datagram size of 1200 bytes.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.2
    //# if
    //# subsequent Initial packets include a different Source Connection ID,
    //# they MUST be discarded.
    &&& p.kind is Initial ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM && (a.len() > 0 ==> p.scid == first_scid(a))
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
    //# Packets with higher packet numbers MUST be protected with either the
    //# same or newer packet protection keys than packets with lower packet
    //# numbers.
    &&& p.kind is OneRtt ==> forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen: n, p: q, .. }
        ==> q.kind is OneRtt && n > gen ==> p.pn < q.pn)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
    //# Even if it has 1-RTT secrets, a client MUST NOT process
    //# incoming 1-RTT protected packets before the TLS handshake is
    //# complete.
    // §5.7 has the same rule for a server.
    &&& p.kind is OneRtt ==> hs_complete(h, cfg, l, a) && {
        let d = ev_data(h[at]).skip(off as int);
        let ks = keys_of(h, cfg, l, a, p.kind, gen)->0;
        kp_bit(d, 1 + quic::cid::LOCAL_CID_LEN as nat, ks.rx.hp) == (gen % 2 == 1)
    }
}

/// B, received side: an opened packet is one the datagram holds, protected by the client with this connection's keys.
pub open spec fn opened_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain) -> bool {
    &&& taken_ok(h, cfg, l, a, at, off, gen, seen, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) matches Ok((Some(q), _))
        && q == p
}

pub open spec fn refused_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain,
    code: u64) -> bool {
    &&& taken_ok(h, cfg, l, a, at, off, gen, seen, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) == Err::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((code, p))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# The data required for detecting duplicates can be limited by
//# maintaining a minimum packet number below which all packets are
//# immediately dropped.
/// After some of the acts `a` packet number `pn` of `k` lay below `MAX_ACK_RANGES` separate runs of opened ones: a server need not
/// remember whether it opened that one. The minimum it keeps then stays, though packets that come later make one run of two.
pub open spec fn forgotten(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|m: int| 0 <= m <= a.len() && #[trigger] below_runs(a.take(m), k, pn)
}

/// Packet `pn` of `k` was opened, and lay below `MAX_ACK_RANGES` runs then or later: a server may have let it go (§13.2.3), and owes no ACK
/// of it any more. One opened after those runs had stood above it is owed its ACK like any other.
pub open spec fn let_go(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|m: int| 0 <= m <= a.len() && #[trigger] below_runs(a.take(m), k, pn) && was_opened(a.take(m), k, pn)
}

/// ... which `s` begins, after `a`.
pub open spec fn below_runs(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|s: Seq<u64>| #[trigger] s.len() == quic::ack_track::MAX_ACK_RANGES && (forall|i: int, j: int|
        0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && forall|i: int|
        0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(a, k, s[i]) && !was_opened(a, k, (s[i] - 1) as u64)
}

} // verus!
