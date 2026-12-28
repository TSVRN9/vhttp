//! Critic of `master::progress::errors_seen`: a datagram with two packets in error, of which the server judges one alone.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::assembly::{came_well, then, there_for};
#[cfg(verus_keep_ghost)]
use crate::heard::is_rx;
#[cfg(verus_keep_ghost)]
use crate::master::acts::*;
#[cfg(verus_keep_ghost)]
use crate::master::handshake::*;
#[cfg(verus_keep_ghost)]
use crate::master::opened::*;
#[cfg(verus_keep_ghost)]
use crate::master::progress::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::packets_left::lemma_quiet_tls;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
#[cfg(verus_keep_ghost)]
use quic::protect::{rfc_open, rfc_unprotect};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// The packet at `x` of `h[at]` is an Initial in error with the header `y`, whose keys life `l` has after `a` and whose number it opened before: a server must drop it (RFC 9000 §12.3).
pub open spec fn bad_twin(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, x: nat, y: SpecPlain) -> bool {
    &&& packet_at(ev_data(h[at]), x) && y.kind is Initial && !discarded(h, cfg, l, a, PacketKind::Initial) && was_opened(a, PacketKind::Initial, y.pn)
    &&& exists|c: u64| #[trigger] unprotected(h, cfg, l, a, ev_data(h[at]), x, PacketKind::Initial, 0, read_against(l, a, at, PacketKind::Initial))
        == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((c, y))
}

/// The Handshake packet `p` of `h[at]` comes from the client's address to an ID we gave the client, the datagram's first; and no PATH_CHALLENGE came to life `l` before.
pub open spec fn well_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain) -> bool {
    &&& p.kind is Handshake
    &&& dcid_of(ev_data(h[at])) == Some(p.dcid) && given_in_use(h, until_tick(l, tick_of(h, at))->0, p.dcid)
    &&& ev_peer(h[at]) == current_path(h, cfg, l, a)
    &&& forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is PathChallenge)
}

/// The datagram `h[at]`, to life `l`, holds two packets in error: a duplicate Initial at `x` (`bad_twin`), and at `off` the Handshake packet `p`, whose number is new (`refused_read`).
pub open spec fn two_in_error(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: nat, y: SpecPlain, off: nat, p: SpecPlain) -> bool {
    let a = then(h, l, at);
    &&& there_for(h, l, at)
    &&& x != off && bad_twin(h, cfg, l, a, at, x, y)
    &&& well_sent(h, cfg, l, a, at, p) && exists|c: u64| #[trigger] refused_read(h, cfg, l, a, at, off, 0, p, c)
}

/// By the end of the turn life `l` took no packet, of the datagram `h[at]` or a later one.
pub open spec fn took_none(h: Seq<Ev>, l: Life, at: int) -> bool {
    let (a, b) = (then(h, l, at), in_turn(h, l, at));
    a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i])
}

/// And the connection goes on.
pub open spec fn kept_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    took_none(h, l, at) && !ending(h, cfg, l, in_turn(h, l, at))
}

/// A packet in error is handed over as its header alone.
proof fn lemma_header_alone(b: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, c: u64, p: SpecPlain)
    requires
        rfc_unprotect(b, ks, lg) == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((c, p)),
    ensures
        p.frames =~= Seq::empty(),
{
}

/// Acts that receive nothing bring no frames, and take back none sent.
proof fn lemma_quiet_frames(h: Seq<Ev>, b: Seq<Act>, x: int, y: int)
    requires
        0 <= x <= y <= b.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] b[i]),
    ensures
        frames_in(h, b.take(y)) == frames_in(h, b.take(x)),
        frames_out(h, b.take(x)).is_prefix_of(frames_out(h, b.take(y))),
    decreases y - x,
{
    if x < y {
        lemma_quiet_frames(h, b, x, y - 1);
        assert(b.take(y).drop_last() =~= b.take(y - 1));
        assert(b.take(y).last() == b[y - 1]);
        assert(!is_rx(b[y - 1]));
        assert(frames_in(h, b.take(y)) =~= frames_in(h, b.take(y - 1)));
    }
}

/// So an ID in use stays in use.
proof fn lemma_quiet_use(h: Seq<Ev>, b: Seq<Act>, x: int, y: int, c: Seq<u8>)
    requires
        0 <= x <= y <= b.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] b[i]),
        given_in_use(h, b.take(x), c),
    ensures
        given_in_use(h, b.take(y), c),
{
    let (s, t) = (b.take(x), b.take(y));
    lemma_quiet_frames(h, b, x, y);
    let g = frames_in(h, s);
    if times_in(g, SpecFrame::RetireConnectionId(0)) == 0 && exists|i: int, j: int| #![trigger s[i]->Sent_ps[j]]
        0 <= i < s.len() && s[i] is Sent && 0 <= j < s[i]->Sent_ps.len() && !(s[i]->Sent_ps[j].kind is OneRtt) && s[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger s[i]->Sent_ps[j]]
            0 <= i < s.len() && s[i] is Sent && 0 <= j < s[i]->Sent_ps.len() && !(s[i]->Sent_ps[j].kind is OneRtt) && s[i]->Sent_ps[j].scid == c;
        assert(t[i] == s[i]);
        assert(t[i]->Sent_ps[j].scid == c);
    } else {
        let i = choose|i: int| 0 <= i < frames_out(h, s).len() && ((#[trigger] frames_out(h, s)[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. }
            && cid == c && times_in(g, SpecFrame::RetireConnectionId(seq)) == 0);
        assert(frames_out(h, t)[i] == frames_out(h, s)[i]);
    }
}

proof fn lemma_none_kept(s: Seq<Fr>, f: spec_fn(Fr) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !f(#[trigger] s[i]),
    ensures
        s.filter(f).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(!f(s[s.len() - 1]));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !f(#[trigger] s.drop_last()[i]) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_none_kept(s.drop_last(), f);
    }
}

/// After no number of the acts `b` a Handshake packet is opened.
#[verifier::opaque]
spec fn none_opened(b: Seq<Act>) -> bool {
    forall|n: int, q: u64| 0 <= n <= b.len() ==> !#[trigger] was_opened(b.take(n), PacketKind::Handshake, q)
}

/// The Initial keys are there, so none was, and none came since.
proof fn lemma_none_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        !discarded(h, cfg, l, a, PacketKind::Initial),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i]),
    ensures
        none_opened(b),
{
    reveal(none_opened);
    assert forall|n: int, q: u64| 0 <= n <= b.len() implies !#[trigger] was_opened(b.take(n), PacketKind::Handshake, q) by {
        let e = b.take(n);
        if was_opened(e, PacketKind::Handshake, q) {
            let i = choose|i: int| 0 <= i < e.len() && ((#[trigger] e[i]) matches Act::Opened { p, .. } && p.kind == PacketKind::Handshake && p.pn == q);
            assert(e[i] == b[i]);
            assert(is_rx(b[i]));
            assert(a[i] == b[i]);
        }
    }
}

/// So no number of theirs is forgotten,
proof fn lemma_none_forgotten(b: Seq<Act>, n: int, pn: u64)
    requires
        none_opened(b),
        0 <= n <= b.len(),
    ensures
        !forgotten(b.take(n), PacketKind::Handshake, pn),
{
    reveal(none_opened);
    let e = b.take(n);
    if forgotten(e, PacketKind::Handshake, pn) {
        let m = choose|m: int| 0 <= m <= e.len() && #[trigger] below_runs(e.take(m), PacketKind::Handshake, pn);
        assert(e.take(m) =~= b.take(m));
        let s = choose|s: Seq<u64>| #[trigger] s.len() == quic::ack_track::MAX_ACK_RANGES && (forall|i: int, j: int|
            0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && forall|i: int|
            0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(e.take(m), PacketKind::Handshake, s[i]) && !was_opened(e.take(m), PacketKind::Handshake, (s[i] - 1) as u64);
        assert(was_opened(b.take(m), PacketKind::Handshake, s[0]));
    }
}

/// and their record is not full.
proof fn lemma_none_full(h: Seq<Ev>, b: Seq<Act>, n: int, pn: u64)
    requires
        none_opened(b),
        0 <= n <= b.len(),
    ensures
        !full_record(h, b.take(n), PacketKind::Handshake, pn),
{
    lemma_none_forgotten(b, n, pn);
    reveal(none_opened);
    let e = b.take(n);
    if full_record(h, e, PacketKind::Handshake, pn) {
        let (s, i) = choose|s: Seq<u64>, i: int| #[trigger] ack_awaited(h, e, PacketKind::Handshake, s, i);
        assert(was_opened(b.take(n), PacketKind::Handshake, s[0]));
    }
}

/// No PATH_CHALLENGE came, so none waits for an answer.
proof fn lemma_none_due(h: Seq<Ev>, b: Seq<Act>, k: int, n: int, x: Addr)
    requires
        0 <= k <= n <= b.len(),
        forall|i: int| k <= i < n ==> !is_rx(#[trigger] b[i]),
        forall|i: int| 0 <= i < frames_in(h, b.take(k)).len() ==> !((#[trigger] frames_in(h, b.take(k))[i]).f is PathChallenge),
    ensures
        echoes_due(h, b.take(n), x) <= 0,
{
    lemma_quiet_frames(h, b, k, n);
    lemma_none_kept(frames_in(h, b.take(n)), |y: Fr| y.peer == x && y.f is PathChallenge);
}

/// The ID is in use and the keys are there, at the end as at the start.
proof fn lemma_in_place(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, k: int, n: int, at: int, p: SpecPlain)
    requires
        1 <= k <= n <= b.len(),
        forall|i: int| k - 1 <= i < n ==> !is_rx(#[trigger] b[i]),
        p.kind is Handshake,
        dcid_of(ev_data(h[at])) == Some(p.dcid),
        given_in_use(h, b.take(k - 1), p.dcid),
        !discarded(h, cfg, l, b.take(k), PacketKind::Handshake),
    ensures
        !misplaced(h, cfg, l, b.take(n), at, p),
{
    lemma_quiet_use(h, b, k - 1, n, p.dcid);
    lemma_quiet_tls(h, cfg, l, b, k, n);
}

/// Of the packet and its place, what the lemmas above need.
#[verifier::opaque]
spec fn clean(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain) -> bool {
    &&& a.len() > 0 && a.is_prefix_of(b) && a.last() is Tick
    &&& forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i])
    &&& p.kind is Handshake && p.frames == Seq::<SpecFrame>::empty()
    &&& dcid_of(ev_data(h[at])) == Some(p.dcid) && given_in_use(h, a.drop_last(), p.dcid)
    &&& !discarded(h, cfg, l, a, PacketKind::Initial) && !discarded(h, cfg, l, a, PacketKind::Handshake)
    &&& ev_peer(h[at]) == current_path(h, cfg, l, a)
    &&& forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is PathChallenge)
}

/// What `clean` gives after `n` acts, where the packet may have its turn: no challenge waits,
proof fn lemma_due_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain, n: int)
    requires
        clean(h, cfg, l, a, b, at, p),
        a.len() <= n <= b.len(),
    ensures
        echoes_due(h, b.take(n), ev_peer(h[at])) <= 0,
{
    reveal(clean);
    assert(b.take(a.len() as int) =~= a);
    lemma_none_due(h, b, a.len() as int, n, ev_peer(h[at]));
}

/// and the packet is in its place.
proof fn lemma_place_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain, n: int)
    requires
        clean(h, cfg, l, a, b, at, p),
        a.len() <= n <= b.len(),
    ensures
        !misplaced(h, cfg, l, b.take(n), at, p),
{
    reveal(clean);
    let k = a.len() as int;
    assert(b.take(k) =~= a);
    assert(b.take(k - 1) =~= a.drop_last());
    assert(b[k - 1] == a[k - 1]);
    lemma_in_place(h, cfg, l, b, k, n, at, p);
}

/// Nor does the packet come from elsewhere, or bring a challenge.
proof fn lemma_plain_header(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain)
    requires
        clean(h, cfg, l, a, b, at, p),
    ensures
        none_opened(b),
        p.kind is Handshake,
        ev_peer(h[at]) == current_path(h, cfg, l, a),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
{
    reveal(clean);
    lemma_none_opened(h, cfg, l, a, b);
    reveal(Seq::filter);
}

/// No reason of `passed_over` is there.
proof fn lemma_no_way_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        clean(h, cfg, l, a, b, at, p),
    ensures
        none_opened(b),
        !passed_over(h, cfg, l, a, b, at, off, p),
{
    lemma_plain_header(h, cfg, l, a, b, at, p);
    assert forall|n: int| a.len() <= n <= b.len() implies #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= 0 by {
        lemma_due_at(h, cfg, l, a, b, at, p, n);
    }
    assert forall|n: int| a.len() <= n <= b.len() implies !#[trigger] misplaced(h, cfg, l, b.take(n), at, p) by {
        lemma_place_at(h, cfg, l, a, b, at, p, n);
    }
    assert forall|n: int| a.len() <= n <= b.len() implies !#[trigger] full_record(h, b.take(n), p.kind, p.pn) by {
        lemma_none_full(h, b, n, p.pn);
    }
}

/// `lemma_header_alone` in the statement's words, and its keys are there.
proof fn lemma_refused_bare(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, p: SpecPlain, c: u64)
    requires
        refused_read(h, cfg, l, a, at, off, 0, p, c),
    ensures
        p.frames =~= Seq::empty(),
        !discarded(h, cfg, l, a, p.kind),
{
    assert(a.take(a.len() as int) =~= a);
    let lg = read_against(l, a, at, p.kind);
    lemma_header_alone(
        ev_data(h[at]).skip(off as int),
        Seq::new(3, |i: int| if i == quic::conn::space_idx(p.kind) { keys_of(h, cfg, l, a, p.kind, 0) } else { None }),
        Seq::new(3, |i: int| lg),
        c,
        p,
    );
}

/// The run is such.
proof fn lemma_clean(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecPlain)
    requires
        well_sent(h, cfg, l, then(h, l, at), at, p),
        took_none(h, l, at),
        p.frames == Seq::<SpecFrame>::empty(),
        !discarded(h, cfg, l, then(h, l, at), PacketKind::Initial) && !discarded(h, cfg, l, then(h, l, at), PacketKind::Handshake),
    ensures
        clean(h, cfg, l, then(h, l, at), in_turn(h, l, at), at, p),
{
    assert(then(h, l, at).drop_last() =~= until_tick(l, tick_of(h, at))->0);
    reveal(clean);
}

/// The packet is one that `errors_seen` asks for.
proof fn lemma_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: nat, y: SpecPlain, off: nat, p: SpecPlain) -> (c: u64)
    requires
        two_in_error(h, cfg, l, at, x, y, off, p),
    ensures
        refused_read(h, cfg, l, then(h, l, at), at, off, 0, p, c),
        addressed(h, cfg, l, at, p),
{
    assert(names_given(h, l, at, p.dcid));
    choose|c: u64| #[trigger] refused_read(h, cfg, l, then(h, l, at), at, off, 0, p, c)
}

/// None of the excuses of `errors_seen` is there.
proof fn lemma_clean_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, c: u64)
    requires
        clean(h, cfg, l, a, b, at, p),
        refused_read(h, cfg, l, a, at, off, 0, p, c) && addressed(h, cfg, l, at, p),
        !ending(h, cfg, l, b),
    ensures
        !errors_seen(h, cfg, l, a, b, at),
{
    lemma_no_way_out(h, cfg, l, a, b, at, off, p);
    lemma_not_opened(h, cfg, l, a, b, at, p);
    crate::critic::fixed::lemma_error_ignored_rejects(h, cfg, l, a, b, at, off, 0, p, c);
}

proof fn lemma_not_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain)
    requires
        clean(h, cfg, l, a, b, at, p),
        none_opened(b),
    ensures
        p.kind is Handshake,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
{
    reveal(clean);
    assert(b.take(a.len() as int) =~= a);
    lemma_none_forgotten(b, a.len() as int, p.pn);
    assert(b.take(b.len() as int) =~= b);
    reveal(none_opened);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// A datagram holds a bad Initial packet that is a duplicate and a bad Handshake packet that is new, in either order. The server drops the first, as it must (§12.3), says nothing of the second and keeps
/// the connection: `errors_seen` refuses it, for the packet that the server did drop is no excuse for the other (row gate-walk-errors).
pub proof fn lemma_second_error_unseen_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: nat, y: SpecPlain, off: nat, p: SpecPlain)
    requires
        two_in_error(h, cfg, l, at, x, y, off, p),
        kept_open(h, cfg, l, at),
    ensures
        !errors_seen(h, cfg, l, then(h, l, at), in_turn(h, l, at), at),
{
    let c = lemma_asked(h, cfg, l, at, x, y, off, p);
    lemma_refused_bare(h, cfg, l, then(h, l, at), at, off, p, c);
    assert(p.kind == PacketKind::Handshake);
    lemma_clean(h, cfg, l, at, p);
    lemma_clean_refused(h, cfg, l, then(h, l, at), in_turn(h, l, at), at, off, p, c);
}

/// `received_ok` has the clause in it,
proof fn lemma_unseen_refused(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int)
    requires
        came_well(h, ls, at) && 0 <= j < ls.len() && there_for(h, ls[j], at),
        !errors_seen(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at),
    ensures
        !received_ok(h, cfg, ls, at),
{
}

/// and `accounts` has that.
proof fn lemma_accounts_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        accounts(h, cfg, ls),
        0 <= at < h.len() && h[at] is Recv,
    ensures
        received_ok(h, cfg, ls, at),
{
}

/// So the master statement refuses the account, whatever else its lives say. What is left as an excuse is of the turn, not of the packets: too few fresh connection IDs drawn (`came_well`).
pub proof fn lemma_second_error_account_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: nat, y: SpecPlain, off: nat, p: SpecPlain)
    requires
        came_well(h, ls, at),
        0 <= j < ls.len(),
        two_in_error(h, cfg, ls[j], at, x, y, off, p),
        kept_open(h, cfg, ls[j], at),
    ensures
        !received_ok(h, cfg, ls, at),
        !accounts(h, cfg, ls),
{
    lemma_second_error_unseen_rejects(h, cfg, ls[j], at, x, y, off, p);
    assert(there_for(h, ls[j], at)) by {
        reveal(two_in_error);
    }
    lemma_unseen_refused(h, cfg, ls, j, at);
    if accounts(h, cfg, ls) {
        lemma_accounts_received(h, cfg, ls, at);
    }
}

} // verus!
