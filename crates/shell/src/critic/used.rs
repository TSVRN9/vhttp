//! The findings that were too strict, each on one history: what the server was wrongly held to is not asked there, and the breach the
//! clause is for is still refused.
#[cfg(verus_keep_ghost)]
use vstd::imap::IMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::clauses::*;
#[cfg(verus_keep_ghost)]
use crate::critic::debt::*;
#[cfg(verus_keep_ghost)]
use crate::critic::drops::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::whole::*;
#[cfg(verus_keep_ghost)]
use crate::critic::hello::opens_to;
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_unprotect;
#[cfg(verus_keep_ghost)]
use crate::critic::retried::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, spec_server_tp_bytes, SpecTp};

verus! {

// ---------------------------------------------------------------------------------------------------------------------
// MM-110: the packet at event 15 of the good run (`get`), which holds the client's close
// ---------------------------------------------------------------------------------------------------------------------

/// The packet, had it come to our spare ID in a datagram that begins with the first.
pub open spec fn astray(r: Run) -> SpecPlain {
    SpecPlain { dcid: spare_cid(r), ..plain(c_close(r)) }
}

/// The run's last datagram names the connection.
proof fn lemma_named_last(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        addressed(hist(r), r.cfg, life(r), 15, plain(c_close(r))),
        dcid_of(ev_data(hist(r)[15])) == Some(our_cid(r)),
{
    lemma_turns(r);
    lemma_until_one(r, 13 + z(r), 15);
    lemma_named(r, 15);
    lemma_not_gone(r, 15);
    lemma_heading(r, 16);
    lemma_names_is(hist(r), r.cfg, life(r), 15, upto(r, 15), our_cid(r));
}

/// It is where a client puts it: to the ID its datagram begins with, one of ours that the client kept, under keys that stay.
#[verifier::spinoff_prover]
proof fn lemma_well_placed(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !misplaced(hist(r), r.cfg, life(r), upto(r, 16), 15, plain(c_close(r))),
{
    lemma_named_last(r);
    lemma_got(r, 16);
    let g = got(r, 16);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is RetireConnectionId) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    lemma_unretired(g);
    let a = upto(r, 16);
    assert(a[2] == act(r, 2));
    assert(a[2]->Sent_ps[0].scid == our_cid(r));
    assert(given_in_use(hist(r), a, our_cid(r)));
    lemma_discarded(r, 16);
}

/// Nothing excuses the server from it.
#[verifier::spinoff_prover]
proof fn lemma_not_passed(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !passed_over(hist(r), r.cfg, life(r), upto(r, 16), upto(r, 16), 15, 0, plain(c_close(r))),
{
    let (h, a, x) = (hist(r), upto(r, 16), ev_peer(hist(r)[15]));
    let p = plain(c_close(r));
    lemma_unforgotten(r);
    lemma_well_placed(r);
    lemma_got(r, 16);
    let g = got(r, 16);
    assert(a.take(16) =~= a);
    let f = |y: Fr| y.peer == x && y.f is PathChallenge;
    assert forall|i: int| 0 <= i < g.len() implies !f(#[trigger] g[i]) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    lemma_filter_none(g, f);
    let e = |f: SpecFrame| f is PathChallenge;
    assert forall|i: int| 0 <= i < p.frames.len() implies !e(#[trigger] p.frames[i]) by {
        assert(i == 0 || i == 1);
    }
    lemma_filter_none(p.frames, e);
    assert(echoes_due(h, a, x) <= 0);
    lemma_placed(r);
}

/// It has its place: the ID it came to is in use, and 1-RTT keys never go.
#[verifier::spinoff_prover]
proof fn lemma_placed(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !misplaced(hist(r), r.cfg, life(r), upto(r, 16), 15, plain(c_close(r))),
{
    let (h, a) = (hist(r), upto(r, 16));
    lemma_named_last(r);
    lemma_got(r, 16);
    let g = got(r, 16);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is RetireConnectionId) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    lemma_unretired(g);
    assert(a[2] == act(r, 2));
    assert(a[2]->Sent_ps[0].scid == our_cid(r));
}

proof fn lemma_filter_none<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !f(#[trigger] s[i]),
    ensures
        s.filter(f).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !f(#[trigger] s.drop_last()[i]) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_filter_none(s.drop_last(), f);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unforgotten(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !forgotten(upto(r, 16), PacketKind::OneRtt, 1),
        !full_record(hist(r), upto(r, 16), PacketKind::OneRtt, 1),
{
    lemma_opened(r, 16);
    assert forall|n: u64| n > 1 implies !#[trigger] was_opened(upto(r, 16), PacketKind::OneRtt, n) by {}
    assert forall|s: Seq<u64>| #[trigger] s.len() == quic::ack_track::MAX_ACK_RANGES implies !(forall|i: int|
        0 <= i < s.len() ==> 1 < #[trigger] s[i] && was_opened(upto(r, 16), PacketKind::OneRtt, s[i]) && !was_opened(
            upto(r, 16),
            PacketKind::OneRtt,
            (s[i] - 1) as u64,
        )) by {
        let n = s[0];
        assert(n > 1 ==> !was_opened(upto(r, 16), PacketKind::OneRtt, n));
    }
    // two packets are no full record
    assert forall|s: Seq<u64>, i: int| !#[trigger] ack_awaited(hist(r), upto(r, 16), PacketKind::OneRtt, s, i) by {
        if ack_awaited(hist(r), upto(r, 16), PacketKind::OneRtt, s, i) {
            assert(s[0] < s[1] && s[1] < s[2]);
            assert(was_opened(upto(r, 16), PacketKind::OneRtt, s[2]));
        }
    }
}

/// The run's last packet opens under keys to be tried.
#[verifier::spinoff_prover]
proof fn lemma_close_opens(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        unprotected(hist(r), r.cfg, life(r), upto(r, 16), ev_data(hist(r)[15]), 0, PacketKind::OneRtt, late_gen(r), largest_opened(
            upto(r, 16),
            PacketKind::OneRtt,
        )) matches Ok((Some(q), _)) && q == plain(c_close(r)),
{
    lemma_opening(r, 16);
    lemma_first_small(r, 16);
    lemma_opens_or_not(
        hist(r),
        r.cfg,
        life(r),
        upto(r, 16),
        ev_data(hist(r)[15]),
        PacketKind::OneRtt,
        late_gen(r),
        largest_opened(upto(r, 16), PacketKind::OneRtt),
        late_keys(r),
        late_gen(r) % 2 == 1,
        plain(c_close(r)),
    );
}

/// A datagram that holds one packet of the newest keys of the key phase shows no generation after them: the Key Phase bit is not its.
#[verifier::spinoff_prover]
proof fn lemma_not_newer_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, key: SpecKeyPair, e: nat, p: SpecPlain, off: nat, lg: Option<u64>, pn: u64)
    requires
        holds(d, key, e % 2 == 1, p),
        p.kind is OneRtt,
        keys_of(h, cfg, l, a, PacketKind::OneRtt, e) == Some(key),
    ensures
        !came_numbered(h, cfg, l, a, d, e + 1, off, lg, pn),
{
    hide(keys_of);
    hide(rfc_unprotect);
    hide(quic::api_spec::p4d::kp_bit);
    if came_numbered(h, cfg, l, a, d, e + 1, off, lg, pn) {
        lemma_holds_header(d, key, e % 2 == 1, p);
        lemma_one_packet(d, off);
        assert(d.skip(0) =~= d);
        lemma_same_hp(h, cfg, l, a, e);
        lemma_same_hp(h, cfg, l, a, e + 1);
        lemma_bit_is(d, key, e % 2 == 1, p);
        reveal(phase_bit);
    }
}

/// Nor does one of a long header: it has no key of its kind among them.
#[verifier::spinoff_prover]
proof fn lemma_not_newer_long(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, key: SpecKeyPair, kp: bool, p: SpecPlain, g: nat, off: nat, lg: Option<u64>, pn: u64)
    requires
        holds(d, key, kp, p),
        !(p.kind is OneRtt),
    ensures
        !came_numbered(h, cfg, l, a, d, g, off, lg, pn),
{
    hide(keys_of);
    hide(rfc_unprotect);
    hide(quic::api_spec::p4d::kp_bit);
    if came_numbered(h, cfg, l, a, d, g, off, lg, pn) {
        lemma_holds_header(d, key, kp, p);
        lemma_one_packet(d, off);
        assert(d.skip(0) =~= d);
        let ks = Seq::new(3, |i: int| if i == space_idx(PacketKind::OneRtt) { keys_of(h, cfg, l, a, PacketKind::OneRtt, g) } else { None });
        lemma_other_kind(d, key, kp, p, ks, Seq::new(3, |i: int| lg));
    }
}

proof fn lemma_other_kind(d: Seq<u8>, key: SpecKeyPair, kp: bool, p: SpecPlain, ks: Seq<Option<SpecKeyPair>>, ln: Seq<Option<u64>>)
    requires
        holds(d, key, kp, p),
        ks[space_idx(p.kind)] is None,
    ensures
        rfc_unprotect(d, ks, ln) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((None, d.len())),
{
    let k0 = Seq::new(3, |i: int| Some(key));
    let l0 = Seq::new(3, |i: int| None::<u64>);
    assert(rfc_unprotect(d, k0, l0) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len()))) by {
        reveal(holds);
        assert(low(l0, p.kind) && k0[space_idx(p.kind)] == Some(key));
    }
    lemma_keyless(d, k0, l0, ks, ln, p);
}

/// No packet under keys newer than the close's came before it: the run's datagrams until then are the client's three.
#[verifier::spinoff_prover]
proof fn lemma_none_newer(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !newer_came(hist(r), r.cfg, life(r), upto(r, 16), 15, late_gen(r), c_close(r).pn),
{
    hide(keys_of);
    let (h, cfg, l, a) = (hist(r), r.cfg, life(r), upto(r, 16));
    let (g, pn) = (late_gen(r), c_close(r).pn);
    lemma_opening(r, 16);
    assert forall|i: int, off: nat, lg: Option<u64>| 0 <= i < 15 && h[i] is Recv implies !#[trigger] came_numbered(h, cfg, l, a, ev_data(h[i]), g + 1, off, lg, pn) by {
        assert(i == 3 || i == 7 || i == 11);
        reveal(bytes_good);
        if i == 3 {
            reveal(opens_to);
            assert(led(r));
            lemma_not_newer_long(h, cfg, l, a, r.d1, rfc_initial_keys(r.p.dcid), false, r.p, g + 1, off, lg, pn);
        } else if i == 7 {
            lemma_not_newer_long(h, cfg, l, a, r.d2, r.hk, false, plain(c_fin(r)), g + 1, off, lg, pn);
        } else {
            lemma_not_newer_short(h, cfg, l, a, r.d3, late_keys(r), g, plain(c_get(r)), off, lg, pn);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_close_tried(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        tries_gen(hist(r), r.cfg, life(r), upto(r, 16), 15, PacketKind::OneRtt, late_gen(r), c_close(r).pn),
{
    lemma_gens(r, 16);
    lemma_none_newer(r);
}

/// Were it left, it is missed.
#[verifier::spinoff_prover]
proof fn lemma_close_missed(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        missed(hist(r), r.cfg, life(r), upto(r, 16), upto(r, 16), 15, 0, late_gen(r), plain(c_close(r))),
{
    lemma_close_opens(r);
    lemma_close_tried(r);
    lemma_named_last(r);
    lemma_take_new(r, 16);
    lemma_may_take(r, 16);
    lemma_unforgotten(r);
    lemma_calm(r, 16);
    lemma_not_passed(r);
    lemma_missed_is(hist(r), r.cfg, life(r), upto(r, 16), upto(r, 16), 15, 0, late_gen(r), plain(c_close(r)));
}

/// MM-110's first half. A packet for our other ID in that datagram is owed nothing; the one that is there, to the ID the datagram begins
/// with, has to be opened: a server that leaves it is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_addressed_dropped_rejects(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !addressed(hist(r), r.cfg, life(r), 15, astray(r)),
        !all_opened(hist(r), r.cfg, life(r), upto(r, 16), upto(r, 16), 15),
{
    let (h, l, a, p) = (hist(r), life(r), upto(r, 16), plain(c_close(r)));
    lemma_named_last(r);
    assert(spare_cid(r) != our_cid(r));
    lemma_misaddressed_unowed(h, r.cfg, l, 15, astray(r));
    lemma_close_missed(r);
    lemma_packet_missed(h, r.cfg, l, a, a, 15, 0, late_gen(r), p);
}

/// The client retires our spare ID in place of asking for its page.
pub open spec fn retires(r: Run) -> SpecPlain {
    SpecPlain { frames: seq![SpecFrame::RetireConnectionId(1)], ..plain(c_get(r)) }
}

pub open spec fn retired_acts(r: Run) -> Seq<Act> {
    upto(r, 8).push(Act::Opened { at: 11, off: 0, gen: 0, seen: 8, p: retires(r) })
}

pub open spec fn retired_life(r: Run) -> Life {
    Life { acts: retired_acts(r).push(Act::Tick { at: 13 }), ..life(r) }
}

#[verifier::spinoff_prover]
proof fn lemma_retired_frames(r: Run)
    requires
        good_run(r),
        r.asked is None,
    ensures
        frames_out(hist(r), retired_acts(r)) == sent(r, 8),
        times_in(frames_in(hist(r), retired_acts(r)), SpecFrame::RetireConnectionId(1)) > 0,
        times_in(frames_in(hist(r), retired_acts(r)), SpecFrame::RetireConnectionId(0)) == 0,
{
    let (h, a) = (hist(r), retired_acts(r));
    assert(a.drop_last() =~= upto(r, 8));
    lemma_sent(r, 8);
    lemma_got(r, 8);
    let g = got(r, 8);
    let x = frs(PacketKind::OneRtt, 0, time_of(h, a), ev_peer(h[11]), retires(r).frames);
    assert(x.len() == 1);
    assert(frames_in(h, a) == g + x);
    assert((g + x).drop_last() =~= g);
    assert((g + x).last() == x[0]);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is RetireConnectionId) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_unretired(g);
}

#[verifier::spinoff_prover]
proof fn lemma_retired_until(r: Run)
    requires
        good_run(r),
        r.asked is None,
    ensures
        until_tick(retired_life(r), 13) == Some(retired_acts(r)),
        born(retired_life(r)) == 3,
        !gone_by(retired_life(r), 15),
{
    let l = retired_life(r);
    assert(l.acts[9] == (Act::Tick { at: 13 }));
    assert forall|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: 13 }) implies i == 9 by {
        if i < 8 {
            assert(l.acts[i] == act(r, i));
            lemma_each(i);
        }
    }
    assert(l.acts.take(9) =~= retired_acts(r));
    assert(l.acts[0] == act(r, 0));
}

/// Our spare ID has one number, and the first ID is still in use.
#[verifier::spinoff_prover]
proof fn lemma_spare_once(r: Run)
    requires
        good_run(r),
        r.asked is None,
    ensures
        forall|n: u64| #[trigger] our_id(hist(r), retired_acts(r), n, spare_cid(r)) ==> n == 1,
        given_in_use(hist(r), retired_acts(r), our_cid(r)),
{
    let (h, a) = (hist(r), retired_acts(r));
    lemma_retired_frames(r);
    let s = sent(r, 8);
    assert(a[2] == act(r, 2));
    assert(a[2]->Sent_ps[0].scid == our_cid(r));
    assert forall|i: int, j: int| #![trigger a[i]->Sent_ps[j]] 0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(
    a[i]->Sent_ps[j].kind is OneRtt) implies a[i]->Sent_ps[j].scid == our_cid(r) by {
        assert(i < 8 ==> a[i] == act(r, i));
        if i < 8 {
            lemma_each(i);
        }
    }
    assert forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).f is NewConnectionId implies s[i].f == spare(r) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
}

/// The ID the client kept.
#[verifier::spinoff_prover]
proof fn lemma_kept_named(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        addressed(hist(r), r.cfg, retired_life(r), 15, plain(c_close(r))),
{
    lemma_turns(r);
    lemma_retired_until(r);
    lemma_spare_once(r);
    lemma_named_last(r);
}

/// MM-110's second half: once the client retired our spare ID, a packet to it is owed nothing. The ID it kept still names the connection,
/// so the server has to look at the packet that comes to that one, and leaving it unopened is refused (as the run's own account shows).
#[verifier::spinoff_prover]
pub proof fn lemma_kept_id_forgotten_rejects(r: Run)
    requires
        good_run(r) && bytes_good(r) && closes(r),
        r.asked is None,
    ensures
        !addressed(hist(r), r.cfg, retired_life(r), 15, astray(r)),
        addressed(hist(r), r.cfg, retired_life(r), 15, plain(c_close(r))),
        !all_opened(hist(r), r.cfg, life(r), upto(r, 16), upto(r, 16), 15),
{
    let (h, l, a) = (hist(r), retired_life(r), retired_acts(r));
    lemma_turns(r);
    lemma_retired_until(r);
    lemma_retired_frames(r);
    lemma_spare_once(r);
    if r.p.dcid == spare_cid(r) {
        lemma_named_last(r);
        lemma_misaddressed_unowed(h, r.cfg, l, 15, astray(r));
    } else {
        lemma_retired_unnamed(h, r.cfg, l, 15, a, 1, astray(r));
    }
    lemma_kept_named(r);
    lemma_addressed_dropped_rejects(r);
}

// ---------------------------------------------------------------------------------------------------------------------
// MM-112: a reset token at the end of a datagram
// ---------------------------------------------------------------------------------------------------------------------

/// The client gave the connection the ID `c` with the reset token `t`, and was sent a packet to it. The last datagram ends in `t`.
pub open spec fn token_run(cfg: SpecConfig, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>, z: Seq<u8>) -> Seq<Ev> {
    seq![
        Ev::Start { cfg },
        Ev::Clock { read: 1, now: 1, slept: None },
        Ev::Rand { bytes: pool },
        Ev::Recv { now: 1, from, bytes: d },
        Ev::Sent { now: 1, to: from, bytes: w, ok: true },
        Ev::Clock { read: 2, now: 2, slept: None },
        Ev::Rand { bytes: pool },
        Ev::Recv { now: 2, from, bytes: z },
    ]
}

pub open spec fn gives_token(c: Seq<u8>, t: Seq<u8>) -> SpecPlain {
    SpecPlain {
        kind: PacketKind::OneRtt,
        dcid: Seq::empty(),
        scid: seq![1u8],
        token: Seq::empty(),
        pn: 0,
        frames: seq![SpecFrame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: c, reset_token: t }],
    }
}

pub open spec fn token_acts(c: Seq<u8>, t: Seq<u8>) -> Seq<Act> {
    seq![
        Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p: gives_token(c, t) },
        Act::Sent { at: 4, ps: just(packet(PacketKind::OneRtt, c, Seq::empty(), 0, Seq::empty(), 0)), gens: seq![0nat] },
    ]
}

pub open spec fn bare_life(acts: Seq<Act>) -> Life {
    Life { odcid: Seq::empty(), tp: Seq::empty(), out: Map::empty(), ids: IMap::empty(), chals: IMap::empty(), acts }
}

pub open spec fn token_life(c: Seq<u8>, t: Seq<u8>) -> Life {
    bare_life(token_acts(c, t).push(Act::Tick { at: 5 }))
}

/// Another connection, which opens a packet of the last datagram.
pub open spec fn opens_last(p: SpecPlain) -> Life {
    bare_life(seq![Act::Opened { at: 7, off: 0, gen: 0, seen: 0, p }])
}

#[verifier::spinoff_prover]
proof fn lemma_token_frames(h: Seq<Ev>, c: Seq<u8>, t: Seq<u8>, b: Seq<Act>)
    requires
        b == token_acts(c, t).push(Act::Tick { at: 5 }),
    ensures
        frames_in(h, b).len() == 1 && frames_in(h, b)[0].f == gives_token(c, t).frames[0] && frames_in(h, b)[0].k is OneRtt,
        frames_out(h, b).len() == 0,
        pkts(h, b).len() == 1,
        frames_in(h, b.take(0)).len() == 0 && frames_in(h, b.take(1)) == frames_in(h, b),
{
    let a = token_acts(c, t);
    assert(b.drop_last() =~= a);
    assert(a.drop_last() =~= b.take(1));
    assert(b.take(1).drop_last() =~= b.take(0));
    assert(b.take(0) =~= Seq::empty());
    let q = packet(PacketKind::OneRtt, c, Seq::empty(), 0, Seq::empty(), 0);
    lemma_of_one(ev_now(h[4]), ev_peer(h[4]), q);
    reveal_with_fuel(frames_in, 4);
    reveal_with_fuel(frames_out, 4);
    reveal_with_fuel(pkts, 4);
    assert(frames_in(h, b) =~= frames_in(h, b.take(1)));
    let fs = gives_token(c, t).frames;
    assert(frs(PacketKind::OneRtt, 0, time_of(h, b.take(1)), ev_peer(h[3]), fs).len() == 1);
}

proof fn lemma_issued_one(g: Seq<Fr>)
    requires
        g.len() == 1,
        g[0].f matches SpecFrame::NewConnectionId { seq, .. } && seq == 1,
    ensures
        forall|q: u64| #[trigger] seqs_issued(g).contains(q) ==> q == 0 || q == 1,
{
    reveal_with_fuel(seqs_issued, 3);
    assert(g.drop_last() =~= Seq::empty());
}

/// Nothing in it ends the connection.
#[verifier::spinoff_prover]
proof fn lemma_token_calm(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>, n: int, x: u64)
    requires
        cfg.params@.active_connection_id_limit >= 2,
    ensures
        !act_broken(h, cfg, token_life(c, t).acts, n, x),
{
    let b = token_life(c, t).acts;
    lemma_token_frames(h, c, t, b);
    if n == 0 {
        let all = frames_in(h, b.take(1));
        assert(all.take(0).push(all[0]) =~= all);
        assert(first_scid(b).len() == 1);
        let y = their_seqs(all, frames_out(h, b.take(0)));
        let two = set![0u64, 1u64];
        lemma_issued_one(all);
        assert forall|q: u64| y.contains(q) implies two.contains(q) by {}
        assert(y.subset_of(two));
        vstd::set_lib::lemma_len_subset(y, two);
        assert(two.len() <= 2);
    } else {
        assert(!(b[1] is Opened) && !(b[2] is Opened));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_token_unspent(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>)
    requires
        cfg.params@.active_connection_id_limit >= 2,
    ensures
        ({
            let (l, b) = (token_life(c, t), token_life(c, t).acts);
            &&& closed_by_us(h, b) is None && !closed_by_them(h, b) && !spent(h, cfg, l, b)
        }),
{
    let l = token_life(c, t);
    let b = l.acts;
    lemma_token_frames(h, c, t, b);
    let a = token_acts(c, t);
    assert(b.drop_last() =~= a);
    assert(a.drop_last() =~= b.take(1));
    assert(b.take(1).drop_last() =~= b.take(0));
    assert(b.take(0) =~= Seq::empty());
    reveal_with_fuel(closed_by_us, 4);
    reveal_with_fuel(sealed, 4);
    let q = packet(PacketKind::OneRtt, c, Seq::empty(), 0, Seq::empty(), 0);
    lemma_of_one(ev_now(h[4]), ev_peer(h[4]), q);
    lemma_no_close(frames_in(h, b));
    reveal_with_fuel(count_of, 3);
    assert(vstd::arithmetic::power2::pow2(31) > 1000) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    assert forall|k: PacketKind| #[trigger] sent_since_ack(h, b, k) <= 1 by {
        pkts(h, b).lemma_filter_len(|x: Pkt| x.k == k && !(top_named(frames_in(h, b), k) matches Some(n) && n >= x.pn));
    }
    lemma_of_one(0, arbitrary(), q);
    lemma_no_close(frames_of(0, arbitrary(), just(q)));
    assert(closed_by_us(h, b) is None);
    assert(!closed_by_them(h, b));
    assert(!spent(h, cfg, l, b));
}

#[verifier::spinoff_prover]
proof fn lemma_token_tls(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>)
    ensures
        tls(h, cfg, token_life(c, t), token_life(c, t).acts).1 == Seq::<tls::flight::SpecTlsEvent>::empty(),
        tls(h, cfg, token_life(c, t), token_life(c, t).acts).2 is None,
        !left_behind(h, cfg, token_life(c, t), token_life(c, t).acts),
{
    let l = token_life(c, t);
    let b = l.acts;
    let a = token_acts(c, t);
    lemma_token_frames(h, c, t, b);
    assert(b.drop_last() =~= a);
    assert(a.drop_last() =~= b.take(1));
    assert(b.take(1).drop_last() =~= b.take(0));
    assert(b.take(0) =~= Seq::empty());
    reveal_with_fuel(tls, 4);
    reveal_with_fuel(tls_fed, 4);
    reveal_with_fuel(count_of, 3);
    reveal_with_fuel(crypto_chunks, 3);
}

#[verifier::spinoff_prover]
proof fn lemma_token_unbroken(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>, x: u64)
    requires
        cfg.params@.active_connection_id_limit >= 2,
    ensures
        !broken(h, cfg, token_life(c, t), token_life(c, t).acts, false, x),
{
    let l = token_life(c, t);
    let b = l.acts;
    lemma_token_tls(h, cfg, c, t);
    assert(!(b[0] is Refused) && !(b[1] is Refused) && !(b[2] is Refused));
    if exists|n: int| #[trigger] act_broken(h, cfg, b, n, x) {
        let n = choose|n: int| #[trigger] act_broken(h, cfg, b, n, x);
        lemma_token_calm(h, cfg, c, t, n, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_token_unread(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>, x: u64)
    ensures
        !broken(h, cfg, token_life(c, t), token_life(c, t).acts, true, x),
{
    let b = token_life(c, t).acts;
    let a = token_acts(c, t);
    lemma_token_frames(h, c, t, b);
    assert(b.drop_last() =~= a);
    assert(a.drop_last() =~= b.take(1));
    assert(b.take(1).drop_last() =~= b.take(0));
    assert(b.take(0) =~= Seq::empty());
    reveal_with_fuel(h3_read, 4);
    assert forall|id: u64| #[trigger] h3_read(b, id) == (0nat, false) by {}
}

#[verifier::spinoff_prover]
proof fn lemma_token_going(h: Seq<Ev>, cfg: SpecConfig, c: Seq<u8>, t: Seq<u8>)
    requires
        cfg.params@.active_connection_id_limit >= 2,
    ensures
        !ending(h, cfg, token_life(c, t), token_life(c, t).acts),
{
    let l = token_life(c, t);
    lemma_token_unspent(h, cfg, c, t);
    if must_close(h, cfg, l, l.acts) {
        let (app, x) = super::closes::lemma_must_broken(h, cfg, l, l.acts);
        if app {
            lemma_token_unread(h, cfg, c, t, x);
        } else {
            lemma_token_unbroken(h, cfg, c, t, x);
        }
    }
}

/// The turn's acts of the connection that took the token: all it has, its tick the last.
#[verifier::spinoff_prover]
proof fn lemma_token_turn(cfg: SpecConfig, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>, z: Seq<u8>, c: Seq<u8>, t: Seq<u8>)
    ensures
        ({
            let h = token_run(cfg, pool, from, d, w, z);
            let l = token_life(c, t);
            &&& tick_of(h, 7) == 5
            &&& until_tick(l, 5) == Some(token_acts(c, t))
            &&& in_turn(h, l, 7) == l.acts
        }),
{
    let h = token_run(cfg, pool, from, d, w, z);
    let l = token_life(c, t);
    let b = l.acts;
    reveal_with_fuel(tick_of, 4);
    assert(b[2] == (Act::Tick { at: 5 }));
    assert forall|i: int| 0 <= i < b.len() && b[i] == (Act::Tick { at: 5 }) implies i == 2 by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert(b.take(2) =~= token_acts(c, t));
    assert(next_clock(h, 7) == 8);
    assert(until_tick(l, 8) is None);
}

/// Its token ends the datagram, and it had sent to that address with the token's ID.
#[verifier::spinoff_prover]
proof fn lemma_token_resets(cfg: SpecConfig, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>, z: Seq<u8>, c: Seq<u8>)
    requires
        z.len() >= 21,
    ensures
        ({
            let h = token_run(cfg, pool, from, d, w, z);
            let t = z.skip(z.len() - 16);
            addrs(h, token_acts(c, t)).contains(from) && is_reset_to(h, token_life(c, t).acts, z, from)
        }),
{
    let h = token_run(cfg, pool, from, d, w, z);
    let t = z.skip(z.len() - 16);
    let a = token_acts(c, t);
    let b = token_life(c, t).acts;
    lemma_token_frames(h, c, t, b);
    reveal_with_fuel(addrs, 3);
    assert(a.drop_last().len() == 1);
    assert(a.drop_last()[0] == a[0]);
    assert(addrs(h, a).contains(from));
    assert(frames_out(h, b) =~= Seq::empty());
    assert(sent_with(h, b[1], c, from));
    assert(frames_in(h, b)[0].f == gives_token(c, t).frames[0]);
    assert(times_in(frames_out(h, b), SpecFrame::RetireConnectionId(1)) == 0);
    assert(!we_retired(h, b, 1));
    assert(is_reset_to(h, b, z, from)) by {
        let x = frames_in(h, b)[0].f;
        assert(x == SpecFrame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: c, reset_token: t });
        assert(x->NewConnectionId_seq == 1 && x->NewConnectionId_cid == c && x->reset_token == z.skip(z.len() - 16));
        assert(1 < b.len() && sent_with(h, b[1], c, from));
        assert(z.len() >= 21);
    }
}

/// Another life opened a packet of `h[7]`.
#[verifier::spinoff_prover]
proof fn lemma_token_beside_last(l: Life, p: SpecPlain)
    ensures
        opened_by_one(seq![l, opens_last(p)], 7),
{
    let two = seq![l, opens_last(p)];
    assert(two[1].acts[0] is Opened && two[1].acts[0]->Opened_at == 7);
    lemma_token_beside_a_packet_unowed(two, 1, 0, 7);
}

/// The life with the token opened none.
#[verifier::spinoff_prover]
proof fn lemma_token_alone(c: Seq<u8>, t: Seq<u8>)
    ensures
        !opened_by_one(seq![token_life(c, t)], 7),
{
    let ls = seq![token_life(c, t)];
    assert forall|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies !(ls[j].acts[i] matches Act::Opened {
        at: n,
        ..
    } && n == 7) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

/// MM-112: when another connection opened a packet of the datagram, the token at its end is nothing to the server. When none did, it
/// is the client's Stateless Reset (RFC 9000 §10.3.1), and a server that passes over it is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_token_passed_over_rejects(cfg: SpecConfig, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>, z: Seq<u8>, c: Seq<u8>, p: SpecPlain)
    requires
        cfg.params@.active_connection_id_limit >= 2,
        z.len() >= 21,
        !unlucky(token_run(cfg, pool, from, d, w, z), seq![token_life(c, z.skip(z.len() - 16))], 6),
    ensures
        ({
            let h = token_run(cfg, pool, from, d, w, z);
            let l = token_life(c, z.skip(z.len() - 16));
            &&& opened_by_one(seq![l, opens_last(p)], 7)
            &&& !received_ok(h, cfg, seq![l], 7)
        }),
{
    let h = token_run(cfg, pool, from, d, w, z);
    let t = z.skip(z.len() - 16);
    let l = token_life(c, t);
    lemma_token_beside_last(l, p);
    let ls = seq![l];
    lemma_token_turn(cfg, pool, from, d, w, z, c, t);
    lemma_token_resets(cfg, pool, from, d, w, z, c);
    lemma_token_going(h, cfg, c, t);
    lemma_token_alone(c, t);
    lemma_reset_ignored_by_all_rejects(h, cfg, ls, 0, token_acts(c, t), 7);
}

// ---------------------------------------------------------------------------------------------------------------------
// MM-113: when a stream is over
// ---------------------------------------------------------------------------------------------------------------------

/// The client opens all of the `m` request streams it may, and gives each up.
pub open spec fn all_given_up(m: u64) -> SpecPlain {
    SpecPlain {
        kind: PacketKind::OneRtt,
        dcid: Seq::empty(),
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 0,
        frames: Seq::new(m as nat, |k: int| SpecFrame::ResetStream { stream_id: (4 * k) as u64, error_code: 0, final_size: 0 }),
    }
}

/// We end each.
pub open spec fn all_ended(m: u64) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        Seq::empty(),
        Seq::empty(),
        0,
        Seq::new(m as nat, |k: int| SpecFrame::Stream { stream_id: (4 * k) as u64, offset: 0, data: Seq::empty(), fin: true }),
        0,
    )
}

pub open spec fn ended_acts(m: u64) -> Seq<Act> {
    seq![
        Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p: all_given_up(m) },
        Act::Sent { at: 4, ps: just(all_ended(m)), gens: seq![0nat] },
    ]
}

/// The client acknowledged it.
pub open spec fn told_acts(m: u64) -> Seq<Act> {
    ended_acts(m).push(Act::Acked { k: PacketKind::OneRtt, pn: 0 })
}

proof fn lemma_no_max(fs: Seq<Fr>, m: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is MaxStreams),
    ensures
        max_streams(fs, true, m) == m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is MaxStreams) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_no_max(fs.drop_last(), m);
    }
}

/// The frames in and out of either.
#[verifier::spinoff_prover]
proof fn lemma_ended_wire(h: Seq<Ev>, m: u64, b: Seq<Act>)
    requires
        b == ended_acts(m) || b == told_acts(m),
    ensures
        frames_in(h, b).len() == m && forall|k: int| 0 <= k < m ==> (#[trigger] frames_in(h, b)[k]).f == all_given_up(m).frames[k],
        frames_out(h, b).len() == m && forall|k: int|
            0 <= k < m ==> (#[trigger] frames_out(h, b)[k]).f == all_ended(m).frames[k] && frames_out(h, b)[k].k is OneRtt && frames_out(h, b)[k].pn == 0,
{
    let a = ended_acts(m);
    let e = Seq::<Act>::empty();
    let o = e.push(a[0]);
    assert(told_acts(m).drop_last() =~= a);
    assert(a.drop_last() =~= o);
    assert(o.drop_last() =~= e);
    lemma_of_one(ev_now(h[4]), ev_peer(h[4]), all_ended(m));
    reveal_with_fuel(frames_in, 4);
    reveal_with_fuel(frames_out, 4);
}

#[verifier::spinoff_prover]
proof fn lemma_ended_frames(h: Seq<Ev>, m: u64, b: Seq<Act>)
    requires
        b == ended_acts(m) || b == told_acts(m),
        m < vstd::arithmetic::power2::pow2(60),
    ensures
        frames_in(h, b).len() == m && forall|k: int| 0 <= k < m ==> (#[trigger] frames_in(h, b)[k]).f == all_given_up(m).frames[k],
        frames_out(h, b).len() == m && forall|k: int|
            0 <= k < m ==> (#[trigger] frames_out(h, b)[k]).f == all_ended(m).frames[k] && frames_out(h, b)[k].k is OneRtt && frames_out(h, b)[k].pn == 0,
        max_streams(kept_out(h, b), true, m) == m,
{
    lemma_ended_wire(h, m, b);
    lemma_ended_unlost(m, b);
    lemma_all_kept(h, b);
    lemma_no_max(frames_out(h, b), m);
}

proof fn lemma_ended_unlost(m: u64, b: Seq<Act>)
    requires
        b == ended_acts(m) || b == told_acts(m),
    ensures
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) is Lost),
{
}

/// Where nothing was declared lost, every frame sent is kept.
proof fn lemma_all_kept(h: Seq<Ev>, b: Seq<Act>)
    requires
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) is Lost),
    ensures
        kept_out(h, b) == frames_out(h, b),
{
    let s = frames_out(h, b);
    let f = |x: Fr| !missing(h, b, x.k, x.pn);
    assert forall|i: int| 0 <= i < s.len() implies f(#[trigger] s[i]) by {
        assert(!is_lost(b, s[i].k, s[i].pn));
    }
    lemma_filter_all(s, f);
}

proof fn lemma_filter_all<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]),
    ensures
        s.filter(f) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies f(#[trigger] s.drop_last()[i]) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_filter_all(s.drop_last(), f);
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

/// Our ends are on the way, so no stream is over.
#[verifier::spinoff_prover]
proof fn lemma_none_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: u64, id: u64)
    requires
        m < vstd::arithmetic::power2::pow2(60),
    ensures
        !stream_over(h, cfg, l, ended_acts(m), id),
{
    let a = ended_acts(m);
    lemma_ended_frames(h, m, a);
    assert forall|k: PacketKind, pn: u64| !#[trigger] is_acked(a, k, pn) by {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Acked) by {
            assert(i == 0 || i == 1);
        }
    }
    lemma_unacked_stream_not_over(h, cfg, l, a, id);
}

#[verifier::spinoff_prover]
proof fn lemma_one_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: u64, k: int)
    requires
        m < vstd::arithmetic::power2::pow2(60),
        0 <= k < m,
    ensures
        stream_over(h, cfg, l, told_acts(m), (4 * k) as u64),
{
    let b = told_acts(m);
    let id = (4 * k) as u64;
    lemma_ended_frames(h, m, b);
    let (g, s) = (frames_in(h, b), frames_out(h, b));
    assert(g[k].f == all_given_up(m).frames[k]);
    assert(reset_by(g, id));
    assert(s[k].f == all_ended(m).frames[k]);
    assert(b[2] == (Act::Acked { k: PacketKind::OneRtt, pn: 0 }));
    assert(is_acked(b, s[k].k, s[k].pn));
    assert(ended_at(s, id, 0));
    assert(byte_reached(h, b, id, 0)) by {
        assert(covers(s[k], id, 0));
    }
    assert(!reset_by(s, id)) by {
        assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is ResetStream) by {
            assert(s[i].f == all_ended(m).frames[i]);
        }
    }
}

/// MM-113: all `m` request streams are used up. While our ends are on the way none is over, and no more streams are owed. Once the client
/// acknowledged them they are: the credit is owed, so a server free to send that gives none and sleeps is refused
/// (`debt::lemma_one_stream_holds_all_rejects`).
#[verifier::spinoff_prover]
pub proof fn lemma_no_streams_after_end_rejects(h: Seq<Ev>, cfg: SpecConfig, m: u64)
    requires
        0 < m < vstd::arithmetic::power2::pow2(60),
        cfg.params@.initial_max_streams_bidi == m,
    ensures
        forall|l: Life, n: u64| !#[trigger] owes_streams(h, cfg, l, ended_acts(m), n),
        forall|l: Life| #[trigger] owes_streams(h, cfg, l, told_acts(m), m),
        m >= 100 ==> forall|l: Life, until: Option<u64>|
            free(h, cfg, l, told_acts(m)) ==> !#[trigger] asleep_ok(h, cfg, l, told_acts(m), until),
{
    let (a, b) = (ended_acts(m), told_acts(m));
    lemma_ended_frames(h, m, a);
    lemma_ended_frames(h, m, b);
    let all = vstd::set_lib::set_int_range(0, m as int);
    vstd::set_lib::lemma_int_range(0, m as int);
    assert forall|l: Life| (#[trigger] streams_open(h, cfg, l, a, m)) == m && streams_open(h, cfg, l, b, m) == 0 by {
        assert(all.filter(|k: int| !stream_over(h, cfg, l, a, (4 * k) as u64)) =~= all) by {
            assert forall|k: int| all.contains(k) implies !stream_over(h, cfg, l, a, (4 * k) as u64) by {
                lemma_none_over(h, cfg, l, m, (4 * k) as u64);
            }
        }
        assert(all.filter(|k: int| !stream_over(h, cfg, l, b, (4 * k) as u64)) =~= Set::empty()) by {
            assert forall|k: int| all.contains(k) implies stream_over(h, cfg, l, b, (4 * k) as u64) by {
                lemma_one_over(h, cfg, l, m, k);
            }
        }
    }
    vstd::arithmetic::power2::lemma2_to64_rest();
    let top = (4 * (m - 1)) as u64;
    assert(frames_in(h, b)[m - 1].f == all_given_up(m).frames[m - 1]);
    assert(all_given_up(m).frames[m - 1] == (SpecFrame::ResetStream { stream_id: top, error_code: 0, final_size: 0 }));
    assert(top % 4 == 0);
    assert(stream_of(frames_in(h, b)[m - 1].f) == Some(top));
    assert(opened_up_to(frames_in(h, b), (4 * (m - 1)) as u64));
    assert forall|l: Life, n: u64| !#[trigger] owes_streams(h, cfg, l, a, n) by {
        assert(streams_open(h, cfg, l, a, m) == m);
    }
    assert forall|l: Life| #[trigger] owes_streams(h, cfg, l, b, m) by {
        assert(streams_open(h, cfg, l, a, m) == m);
    }
    if m >= 100 {
        assert forall|l: Life, until: Option<u64>| free(h, cfg, l, b) implies !#[trigger] asleep_ok(h, cfg, l, b, until) by {
            assert forall|k: int| 0 <= k < m && k != -1 implies #[trigger] stream_over(h, cfg, l, b, (4 * k) as u64) by {
                lemma_one_over(h, cfg, l, m, k);
            }
            lemma_one_stream_holds_all_rejects(h, cfg, l, b, until, m, -1);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// MM-115: the addresses a connection keeps
// ---------------------------------------------------------------------------------------------------------------------

/// A datagram from each address of `xs`, after the start.
pub open spec fn moved_run(cfg: SpecConfig, xs: Seq<Addr>, d: Seq<u8>) -> Seq<Ev> {
    Seq::new(1 + xs.len(), |i: int| if i == 0 { Ev::Start { cfg } } else { Ev::Recv { now: 1, from: xs[i - 1], bytes: d } })
}

/// A packet of each opened.
pub open spec fn moved_acts(n: nat, p: SpecPlain) -> Seq<Act> {
    Seq::new(n, |i: int| Act::Opened { at: 1 + i, off: 0, gen: 0, seen: i as nat, p })
}

proof fn lemma_moved(cfg: SpecConfig, xs: Seq<Addr>, d: Seq<u8>, p: SpecPlain, n: nat)
    requires
        n <= xs.len(),
        xs.no_duplicates(),
    ensures
        addrs(moved_run(cfg, xs, d), moved_acts(n, p)).finite(),
        addrs(moved_run(cfg, xs, d), moved_acts(n, p)).len() == n,
        forall|x: Addr| #[trigger] addrs(moved_run(cfg, xs, d), moved_acts(n, p)).contains(x) <==> exists|i: int| 0 <= i < n && xs[i] == x,
    decreases n,
{
    let h = moved_run(cfg, xs, d);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_moved(cfg, xs, d, p, m);
        assert(moved_acts(n, p).drop_last() =~= moved_acts(m, p));
        assert(ev_peer(h[1 + m as int]) == xs[m as int]);
        assert(addrs(h, moved_acts(n, p)) == addrs(h, moved_acts(m, p)).insert(xs[m as int]));
        assert(!addrs(h, moved_acts(m, p)).contains(xs[m as int]));
        assert forall|x: Addr| #[trigger] addrs(h, moved_acts(n, p)).contains(x) <==> exists|i: int| 0 <= i < n && xs[i] == x by {
            if addrs(h, moved_acts(m, p)).contains(x) {
                let i = choose|i: int| 0 <= i < m && xs[i] == x;
                assert(0 <= i < n && xs[i] == x);
            }
            if x == xs[m as int] {
                assert(0 <= m < n && xs[m as int] == x);
            }
        }
    }
}

/// MM-115: a connection that opened packets from as many addresses as it keeps takes none from a further one, `y`. Once it forgot the
/// first it does; and forgetting the second too, for want of room there now is, is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_forgets_two_rejects(cfg: SpecConfig, l: Life, xs: Seq<Addr>, y: Addr, d: Seq<u8>, p: SpecPlain)
    requires
        xs.len() == quic::path::MAX_PATHS,
        xs.no_duplicates() && !xs.contains(y),
        y.local == xs[0].local,
    ensures
        ({
            let h = moved_run(cfg, xs, d);
            let a = moved_acts(xs.len(), p);
            &&& !takes_from(h, a, y)
            &&& takes_from(h, a.push(Act::Dropped { to: xs[0] }), y)
            &&& !act_ok(h, cfg, l, a.push(Act::Dropped { to: xs[0] }), Act::Dropped { to: xs[1] })
        }),
{
    let h = moved_run(cfg, xs, d);
    let a = moved_acts(xs.len(), p);
    lemma_moved(cfg, xs, d, p, xs.len());
    assert(0 <= 0 < xs.len() && xs[0] == xs[0]);
    assert(addrs(h, a).contains(xs[0]));
    assert(at_home(h, a, y)) by {
        assert(a[0]->Opened_at == 1 && ev_peer(h[1]) == xs[0]);
    }
    lemma_forgotten_makes_room(h, cfg, l, a, xs[0], y, xs[1]);
}

// ---------------------------------------------------------------------------------------------------------------------
// MM-119: the first Initial of the good run comes again at the end
// ---------------------------------------------------------------------------------------------------------------------

pub open spec fn late_run(r: Run) -> Seq<Ev> {
    hist(r).update(15, Ev::Recv { now: r.t4, from: r.from, bytes: r.d1 })
}

pub open spec fn late_life(r: Run) -> Life {
    Life { acts: upto(r, 16), ..life(r) }
}

/// It opens a connection, if none it names is there.
#[verifier::spinoff_prover]
proof fn lemma_late_opens(r: Run)
    requires
        good_run(r) && bytes_good(r),
        r.asked is None,
    ensures
        opens_conn(late_run(r), r.cfg, Seq::empty(), 15),
        dcid_of(ev_data(late_run(r)[15])) == Some(r.p.dcid),
{
    reveal(bytes_good);
    let h = late_run(r);
    assert(ev_data(h[15]) == r.d1);
    crate::critic::hello::lemma_opens_names(r.d1, r.p.dcid, r.p, 1200);
    lemma_opens_first(r.d1, r.p.dcid, r.p, 1200);
}

#[verifier::spinoff_prover]
proof fn lemma_late_token(r: Run)
    requires
        good_run(r) && bytes_good(r),
        r.asked is None,
    ensures
        !(token_in(late_run(r), r.cfg, 15) is Stale),
{
    reveal(bytes_good);
    reveal(led);
    let h = late_run(r);
    assert(ev_data(h[15]) == r.d1 && ev_peer(h[15]) == r.from && ev_now(h[15]) == r.t4);
    if quic::api_spec::p10a::initial_of(r.d1) is Some {
        crate::critic::alert::lemma_no_token(r.cfg.retry_key, quic::api_spec::p10a::initial_of(r.d1)->Some_0.2, r.from.b@, r.t4);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_opens_first(d: Seq<u8>, c: Seq<u8>, p: SpecPlain, n: nat)
    requires
        crate::critic::hello::opens_to(d, c, p, n),
    ensures
        quic::protect::rfc_unprotect(d, seq![Some(quictls::keys::rfc_initial_keys(c)), None, None], seq![None, None, None]) == Ok::<
            (Option<SpecPlain>, nat),
            (u64, SpecPlain),
        >((Some(p), n)),
{
    hide(quictls::keys::rfc_initial_keys);
    let ks = seq![Some(quictls::keys::rfc_initial_keys(c)), None, None];
    let lg: Seq<Option<u64>> = seq![None, None, None];
    assert(ks.len() == 3 && lg.len() == 3 && lg[0] is None);
    assert(ks[0] == Some(quictls::keys::rfc_initial_keys(c)));
    lemma_opens_any(d, c, p, n, ks, lg);
}

#[verifier::spinoff_prover]
proof fn lemma_opens_any(d: Seq<u8>, c: Seq<u8>, p: SpecPlain, n: nat, ks: Seq<Option<quic::aead::SpecKeyPair>>, lg: Seq<Option<u64>>)
    requires
        crate::critic::hello::opens_to(d, c, p, n),
        ks.len() == 3 && lg.len() == 3 && ks[0] == Some(quictls::keys::rfc_initial_keys(c)) && lg[0] is None,
    ensures
        quic::protect::rfc_unprotect(d, ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), n)),
{
    reveal(crate::critic::hello::opens_to);
}

/// One draw stands between the clock read and the datagram.
#[verifier::spinoff_prover]
proof fn lemma_one_draw(h: Seq<Ev>, ls: Seq<Life>, at: int, t: int)
    requires
        t == at - 2,
        !unlucky(h, ls, at - 1),
    ensures
        forall|q: int| t < q < at ==> !#[trigger] unlucky(h, ls, q),
{
    hide(unlucky);
}

/// With no connection there, nor another reason, the client's first datagram may not be left.
#[verifier::spinoff_prover]
proof fn lemma_nobody_answers(h: Seq<Ev>, cfg: SpecConfig, at: int)
    requires
        at + 1 == h.len(),
        opens_conn(h, cfg, Seq::empty(), at),
        !stopped(h, at),
        !(token_in(h, cfg, at) is Stale),
        forall|q: int| tick_of(h, at) < q < at ==> !#[trigger] unlucky(h, Seq::empty(), q),
    ensures
        !received_ok(h, cfg, Seq::empty(), at),
{
    hide(ends_in_given);
    let none = Seq::<Life>::empty();
    crate::critic::answers::lemma_none_given(h, cfg, none, at);
    let x = alive(h, none, at);
    assert(x =~= Set::empty());
    assert(unfinished(h, none, at) =~= Set::empty());
}

#[verifier::spinoff_prover]
proof fn lemma_late_turn(r: Run)
    requires
        !r.short,
        r.asked is None,
    ensures
        late_run(r).len() == 16,
        tick_of(late_run(r), 15) == 13,
        !stopped(late_run(r), 15),
{
    let h = late_run(r);
    lemma_event(r);
    assert(h[13] == event(r, 13) && h[14] == event(r, 14));
    assert(h[13] is Clock && !(h[14] is Clock) && !(h[15] is Clock));
    reveal_with_fuel(tick_of, 4);
    assert(tick_of(h, 15) == 13);
    assert(!stopped(h, 15)) by {
        assert forall|i: int| 0 <= i < 15 implies !((#[trigger] h[i]) is Stop) by {
            assert(h[i] == event(r, i));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_late_acts(r: Run)
    requires
        r.asked is None,
    ensures
        born(late_life(r)) == 3,
        !gone_by(late_life(r), 15),
{
    let l = late_life(r);
    assert(l.acts[0] == act(r, 0) && l.acts.last() == act(r, 15));
}

#[verifier::spinoff_prover]
proof fn lemma_known_alone(h: Seq<Ev>, l: Life, at: int)
    requires
        born(l) < at && !gone_by(l, at),
        dcid_of(ev_data(h[at])) == Some(l.odcid),
    ensures
        remembered(h, seq![l], at),
{
    lemma_late_first_initial_unowed(h, seq![l], at, 0);
}

#[verifier::spinoff_prover]
proof fn lemma_late_remembered(r: Run)
    requires
        good_run(r) && bytes_good(r),
        r.asked is None,
    ensures
        remembered(late_run(r), seq![late_life(r)], 15),
{
    lemma_late_opens(r);
    lemma_late_acts(r);
    lemma_known_alone(late_run(r), late_life(r), 15);
}

/// MM-119: a late copy of a client's first Initial is owed nothing while the server knows whose it is. The same datagram with no such
/// connection there is a client's first, and a server that does nothing with it is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_first_initial_forgotten_rejects(r: Run)
    requires
        good_run(r) && bytes_good(r),
        r.asked is None,
        !unlucky(late_run(r), Seq::empty(), 14),
    ensures
        remembered(late_run(r), seq![late_life(r)], 15),
        !received_ok(late_run(r), r.cfg, Seq::empty(), 15),
{
    lemma_late_remembered(r);
    lemma_late_opens(r);
    lemma_late_turn(r);
    lemma_late_token(r);
    lemma_one_draw(late_run(r), Seq::empty(), 15, 13);
    lemma_nobody_answers(late_run(r), r.cfg, 15);
}

// ---------------------------------------------------------------------------------------------------------------------
// W1: the connection after a Retry (`retried`)
// ---------------------------------------------------------------------------------------------------------------------

/// The accepted run of `retried`: the connection that comes back with the Retry's token has to name both IDs in its parameters. Those that do
/// are taken; those of a connection without a Retry (`t`) are refused.
#[verifier::spinoff_prover]
pub proof fn lemma_retried_untold_rejects(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, read2: u64, pool2: Seq<u8>,
    d2: Seq<u8>, p: SpecPlain, scid: Seq<u8>, t: SpecTp)
    requires
        pool.len() == crate::io::RAND_POOL,
        crate::critic::retry_run::first_initial(d, pool),
        comes_back(cfg, read, pool, from, d, read2, d2, p),
        quic::tp::server_tp_wf(retried_params(cfg, first_id(d), p.dcid, scid)),
        quic::tp::server_tp_wf(t) && t.retry_source_connection_id is None,
    ensures
        ({
            let h = retried_run(cfg, read, pool, from, ok, d, read2, pool2, d2);
            let l = retried_life(p);
            &&& accounts(h, cfg, Seq::empty().push(l))
            &&& tp_ok(h, cfg, Life { tp: spec_server_tp_bytes(retried_params(cfg, first_id(d), p.dcid, scid)), ..l }, scid)
            &&& !tp_ok(h, cfg, Life { tp: spec_server_tp_bytes(t), ..l }, scid)
        }),
{
    let h = retried_run(cfg, read, pool, from, ok, d, read2, pool2, d2);
    let l = retried_life(p);
    lemma_good_retried(cfg, read, pool, from, ok, d, read2, pool2, d2, p);
    let told = Life { tp: spec_server_tp_bytes(retried_params(cfg, first_id(d), p.dcid, scid)), ..l };
    let untold = Life { tp: spec_server_tp_bytes(t), ..l };
    assert(born(told) == 7 && born(untold) == 7);
    lemma_retried_params(h, cfg, told, first_id(d), scid);
    quic::tp::theorem_server_tp_roundtrip(t);
    lemma_retry_untold_rejects(h, cfg, untold, scid, t);
}

} // verus!
