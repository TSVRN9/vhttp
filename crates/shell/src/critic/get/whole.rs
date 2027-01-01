//! The good run as a whole: the handshake, one GET, its response and the client's close. The master's account takes it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{act_fine, acts_fine, b_params, life_fine, tokens_fine};
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::asleep::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::idle::lemma_gone_act;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::{lemma_all_sent, lemma_lost_act, waited};
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::settles::*;
#[cfg(verus_keep_ghost)]
use crate::critic::hello::{lemma_alone, lemma_no_name, lemma_received_by_birth};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_dcid, rfc_reset_token};

verus! {

// ---------------------------------------------------------------------------------------------------------------------
// Turns
// ---------------------------------------------------------------------------------------------------------------------

/// An act is one of the seventeen, or of the three more when the response goes again.
proof fn lemma_each_all(r: Run, i: int)
    requires
        0 <= i < ends(r),
    ensures
        i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i
            == 13 || i == 14 || i == 15 || i == 16 || lossy(r) && (i == 17 || i == 18 || i == 19),
{
}

pub proof fn lemma_until_one(r: Run, at: int, n: nat)
    requires
        at == 5 + z(r) && n == 3 || at == 9 + z(r) && n == 7 || at == 13 + z(r) && n == 15,
    ensures
        until_tick(life(r), at) == Some(upto(r, n)),
{
    let l = life(r);
    assert(l.acts[n as int] == act(r, n as int));
    assert forall|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at }) implies i == n by {
        lemma_each_all(r, i);
    }
    lemma_take(r, n, ends(r));
}

pub proof fn lemma_until_none(r: Run, at: int)
    requires
        at != 5 + z(r) && at != 9 + z(r) && at != 13 + z(r),
    ensures
        until_tick(life(r), at) is None,
{
    let l = life(r);
    assert forall|i: int| 0 <= i < l.acts.len() implies l.acts[i] != (Act::Tick { at }) by {
        lemma_each_all(r, i);
    }
}

/// The acts done by the end of each turn.
proof fn lemma_in_turn(r: Run, i: nat, b: nat)
    requires
        i == 4 && b == 7 || i == 8 && b == 15 || i == 16 && b == 17 && closes(r),
    ensures
        in_turn(hist(r), life(r), place(r, i)) == upto(r, b),
{
    let h = hist(r);
    lemma_event(r);
    reveal_with_fuel(next_clock, 4);
    if i == 4 {
        assert(next_clock(h, 7 + z(r)) == 9 + z(r));
        lemma_until_one(r, 9 + z(r), 7);
    } else if i == 8 {
        assert(next_clock(h, 11 + z(r)) == 13 + z(r));
        lemma_until_one(r, 13 + z(r), 15);
    } else {
        assert(next_clock(h, 15 + z(r)) == 16 + z(r));
        lemma_until_none(r, 16 + z(r));
    }
}

proof fn lemma_one_clock(r: Run)
    requires
        roomy_run(r),
        !r.short,
        bytes_good(r),
    ensures
        one_clock(hist(r)),
{
    let h = hist(r);
    reveal(bytes_good);
    reveal(led);
    lemma_event(r);
    lemma_turns(r);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(h[at] == event(r, at));
        let i = at - z(r);
        assert(0 <= at <= z(r) || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8 || i == 9 || i == 10 || i == 11
            || i == 12 || i == 13 || i == 14 || i == 15);
    }
}

proof fn lemma_clocks_le(h: Seq<Ev>)
    ensures
        clocks(h).len() <= h.len(),
    decreases h.len(),
{
    if h.len() > 0 {
        lemma_clocks_le(h.drop_last());
    }
}

/// What each event is.
pub proof fn lemma_kinds(r: Run)
    requires
        !r.short,
    ensures
        forall|at: int| 0 <= at < 16 + z(r) && #[trigger] hist(r)[at] is Clock ==> at == 1 || at == 1 + z(r) || at == 5 + z(r) || at == 9 + z(r) || at == 13 + z(r),
        forall|at: int| 0 <= at < 16 + z(r) && #[trigger] hist(r)[at] is Recv ==> at == 3 || at == 3 + z(r) || at == 7 + z(r) || at == 11 + z(r) || at == 15 + z(r) && !lossy(r),
        forall|at: int| 0 <= at < 16 + z(r) && #[trigger] hist(r)[at] is Sent ==> at == 4 || at == 4 + z(r) || at == 8 + z(r) || at == 12 + z(r) || at == 15 + z(r) && lossy(r),
        forall|at: int| 0 <= at < 16 + z(r) ==> ((#[trigger] hist(r)[at]) matches Ev::Clock { slept, .. } ==> slept is None || at == 13 + z(r) && slept == Some(Some(nap(r)))),
{
    lemma_event(r);
}

// ---------------------------------------------------------------------------------------------------------------------
// The connection's own clauses
// ---------------------------------------------------------------------------------------------------------------------

proof fn lemma_no_goaway(gs: Seq<u64>)
    requires
        ctrl_preamble() == ctrl_preamble() + goaway_frames(gs),
    ensures
        gs.len() == 0,
{
    assert(goaway_frames(gs).len() == 0);
}

proof fn lemma_goaways(r: Run)
    ensures
        goaways_ok(hist(r), life(r)),
{
    assert forall|gs: Seq<u64>| life(r).out[3] == ctrl_preamble() + #[trigger] goaway_frames(gs) implies gs.len() == 0 by {
        lemma_no_goaway(gs);
    }
}

/// The one spare ID is all it issues.
proof fn lemma_one_spare(r: Run)
    requires
        good_run(r),
    ensures
        ({
            let s = frames_out(hist(r), life(r).acts);
            &&& s.len() > 5 && s[5].f == spare(r)
            &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f is NewConnectionId ==> s[i].f == spare(r))
        }),
{
    if lossy(r) {
        lemma_all_sent(r);
    } else {
        lemma_sent(r, 17);
    }
    let s = frames_out(hist(r), life(r).acts);
    assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]).f is NewConnectionId ==> s[i].f == spare(r)) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
    }
}

proof fn lemma_tokens(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        tokens_fine(hist(r), r.cfg, life(r)),
{
    let h = hist(r);
    lemma_params(r);
    lemma_event(r);
    lemma_turns(r);
    let s = frames_out(h, life(r).acts);
    lemma_one_spare(r);
    assert(cand_off(0) == 0 && cand_off(1) == 24);
    crate::critic::hello::lemma_drawn_two(h, 16 + z(r), Use::Id, r.pool1, 2 + z(r), 0);
    crate::critic::hello::lemma_drawn_two(h, 16 + z(r), Use::Id, r.pool1, 2 + z(r), 24);
    let l = life(r);
    let (c0, c1, key) = (our_cid(r), spare_cid(r), r.cfg.reset_key);
    let (w0, w1): ((int, int), (int, int)) = ((2 + z(r), crate::io::RAND_POOL as int), (2 + z(r), crate::io::RAND_POOL + 24));
    assert(l.ids[0] == w0 && l.ids[1] == w1);
    assert(drawn_at(h, h.len() as int, Use::Id, c0, w0.0, w0.1) && drawn_at(h, h.len() as int, Use::Id, c1, w1.0, w1.1));
    assert(id_made_at(h, c0, w0) && id_made_at(h, c1, w1));
    assert(frames_out(h, l.acts) == s);
    assert forall|cid: Seq<u8>, x: Seq<u8>| #[trigger] token_given(h, l, cid, x) implies (cid == c0 || cid == c1) && x == rfc_reset_token(key, cid) by {}
    assert forall|seq: u64, c: Seq<u8>| #[trigger] id_given(h, l, seq, c) implies seq == 0 && c == c0 || seq == 1 && c == c1 by {}
    reveal(tokens_fine);
}

proof fn lemma_acts(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        acts_fine(hist(r), r.cfg, life(r)),
{
    let l = life(r);
    reveal(acts_fine);
    assert forall|i: int| 0 <= i < l.acts.len() implies act_fine(hist(r), r.cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        lemma_take(r, i as nat, ends(r));
        lemma_one_act(r, i as nat);
    }
}

proof fn lemma_one_act(r: Run, i: nat)
    requires
        i < ends(r),
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, i), act(r, i as int)),
{
    if i == 0 {
        lemma_first_open(r);
    } else if i >= 16 && lossy(r) {
        lemma_lost_act(r, i);
    } else if i == 16 && r.idle {
        lemma_gone_act(r);
    } else if opening(i) {
        lemma_open_act(r, i);
    } else if sending(i) {
        lemma_sent_act(r, i);
    } else if i == 1 || i == 5 {
        lemma_tls_act(r, i);
    } else if i == 9 {
        lemma_read_act(r);
    } else if i == 10 {
        lemma_read_ctrl_act(r);
    } else if i == 11 {
        lemma_reply_act(r);
    } else if i == 12 {
        lemma_acked_act(r);
    } else if i == 14 {
        lemma_counted_act(r);
    } else {
        lemma_tick_act(r, i);
    }
}

/// The clock reads are in order, and every one after the birth is there.
proof fn lemma_ticks(r: Run)
    requires
        !r.short,
    ensures
        forall|i: int, j: int| 0 <= i < j < ends(r) ==> ((#[trigger] life(r).acts[i]) matches Act::Tick { at } ==> ((#[trigger] life(r).acts[j]) matches
            Act::Tick { at: b } ==> at < b)),
        forall|at: int| 3 + z(r) < at < 16 + z(r) && #[trigger] hist(r)[at] is Clock ==> until_tick(life(r), at) is Some,
{
    lemma_kinds(r);
    lemma_until_one(r, 5 + z(r), 3);
    lemma_until_one(r, 9 + z(r), 7);
    lemma_until_one(r, 13 + z(r), 15);
    assert forall|i: int, j: int| 0 <= i < j < ends(r) implies ((#[trigger] life(r).acts[i]) matches Act::Tick { at } ==> ((#[trigger] life(r).acts[j]) matches
        Act::Tick { at: b } ==> at < b)) by {
        lemma_each_all(r, i);
        lemma_each_all(r, j);
    }
}

/// `life_ok` from its clauses.
pub proof fn lemma_life_is(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() > 0,
        forall|i: int| 0 <= i < l.acts.len() ==> !((#[trigger] l.acts[i]) is Refused),
        tokens_fine(h, cfg, l),
        goaways_ok(h, l),
        acts_fine(h, cfg, l),
        forall|i: int, j: int| 0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((#[trigger] l.acts[j]) matches
            Act::Tick { at: b } ==> at < b)),
        forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(l, at) is Some,
        forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(u), .. } ==> (until_tick(l, at) matches Some(a)
            ==> sleeps_ok(h.take(at), cfg, l, a, u))),
    ensures
        life_fine(h, cfg, l),
{
    reveal(refused_live);
    reveal(tokens_fine);
    reveal(acts_fine);
    reveal(act_fine);
    reveal(life_fine);
    reveal(sleeps_ok);
}

proof fn lemma_life(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        life_fine(hist(r), r.cfg, life(r)),
{
    lemma_tokens(r);
    lemma_goaways(r);
    lemma_acts(r);
    lemma_ticks(r);
    lemma_kinds(r);
    assert(life(r).acts[0] == act(r, 0));
    lemma_until_one(r, 13 + z(r), 15);
    lemma_asleep(r);
    lemma_life_is(hist(r), r.cfg, life(r));
}

// ---------------------------------------------------------------------------------------------------------------------
// Every datagram is accounted for
// ---------------------------------------------------------------------------------------------------------------------

/// `received_ok` and `answered_ok`, opaque.
#[verifier::opaque]
pub open spec fn received_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at)
}

/// What the header of the connection's first datagram says.
proof fn lemma_birth_header(r: Run)
    requires
        bytes_good(r),
    ensures
        rfc_reset_dcid(r.d1) is None,
        !(quic::header::rfc_header(r.d1, quic::cid::LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::UnsupportedVersion { .. })),
{
    reveal(bytes_good);
    reveal(led);
    if r.asked is Some {
        crate::critic::retry_run::lemma_initial_is(r.d1);
    }
}

proof fn lemma_birth(r: Run, ls: Seq<Life>)
    requires
        good_run(r),
        bytes_good(r),
        ls.len() == 1 && ls[0] == life(r),
    ensures
        received_fine(hist(r), r.cfg, ls, 3 + z(r)),
{
    reveal(bytes_good);
    lemma_event(r);
    lemma_turns(r);
    lemma_until_none(r, 1 + z(r));
    assert(life(r).acts[0] == act(r, 0));
    assert(born(ls[0]) == 3 + z(r));
    lemma_birth_header(r);
    lemma_no_name(hist(r), r.cfg, ls, 3 + z(r));
    lemma_first_whole(hist(r), r.cfg, life(r), 3 + z(r), r.d1, r.p, 1200);
    lemma_received_by_birth(hist(r), r.cfg, ls, 3 + z(r));
    reveal(received_fine);
}

/// A datagram that names a connection of ours opens none.
proof fn lemma_opens_none(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, c: Seq<u8>)
    requires
        ls.len() == 1,
        dcid_of(ev_data(h[at])) == Some(c),
        names(h, cfg, ls[0], at, c),
    ensures
        !opens_conn(h, cfg, ls, at),
{
}

/// It is taken up by the connection.
proof fn lemma_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        taken_up(h, cfg, l, a, b, at),
        exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: n, .. } && n == at),
    ensures
        seen_whole(h, cfg, l, a, b, at),
{
    reveal(taken_up);
    reveal(seen_whole);
}

#[verifier::opaque]
pub open spec fn seen_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    all_opened(h, cfg, l, a, b, at) && errors_seen(h, cfg, l, a, b, at) && reset_seen(h, cfg, l, b, at)
}

/// The connection's own clause of `received_ok`.
#[verifier::opaque]
pub open spec fn takes_it(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) matches Some(a) ==> !takes_from(h, a, ev_peer(h[at])) || {
        let a1 = a.push(Act::Tick { at: tick_of(h, at) });
        &&& all_opened(h, cfg, l, a1, in_turn(h, l, at), at)
        &&& errors_seen(h, cfg, l, a1, in_turn(h, l, at), at)
        &&& reset_seen(h, cfg, l, in_turn(h, l, at), at)
    }
}

proof fn lemma_takes_it(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, a: Seq<Act>)
    requires
        until_tick(l, tick_of(h, at)) == Some(a),
        seen_whole(h, cfg, l, a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, l, at), at),
    ensures
        takes_it(h, cfg, l, at),
{
    reveal(seen_whole);
    reveal(takes_it);
}

/// It is one connection's: it neither opens one nor has an unsupported version.
#[verifier::opaque]
pub open spec fn known(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    &&& !opens_conn(h, cfg, ls, at) && crate::critic::answers::version_ours(ev_data(h[at]))
    &&& rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> known_id(h, ls, at, c)
}

/// A connection there issued `c`: a datagram to it is owed no reset (RFC 9000 §10.3).
pub open spec fn known_id(h: Seq<Ev>, ls: Seq<Life>, at: int, c: Seq<u8>) -> bool {
    exists|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) && issued_id(h, ls[j], c)
}

/// A datagram to our connection ID, taken up by the one connection there is.
proof fn lemma_received_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int| 0 <= j < ls.len() ==> takes_it(h, cfg, #[trigger] ls[j], at),
        known(h, cfg, ls, at),
        forall|j: int| 0 <= j < ls.len() ==> born(#[trigger] ls[j]) != at,
    ensures
        received_fine(h, cfg, ls, at),
{
    reveal(known);
    crate::critic::answers::lemma_version_ours(h, cfg, ls, at);
    crate::critic::answers::lemma_known_answer(h, cfg, ls, at);
    reveal(takes_it);
    reveal(received_fine);
}

pub proof fn lemma_named(r: Run, n: nat)
    requires
        n == 3 || n == 7 || n == 15,
        roomy_run(r),
        !r.short,
    ensures
        in_use(hist(r), r.cfg, life(r), upto(r, n), our_cid(r)),
{
    lemma_got(r, n);
    let g = got(r, n);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is RetireConnectionId) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    lemma_unretired(g);
    assert(upto(r, n)[2] == act(r, 2));
    assert(upto(r, n)[2]->Sent_ps[0].scid == our_cid(r));
}

pub proof fn lemma_unretired(g: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < g.len() ==> !((#[trigger] g[i]).f is RetireConnectionId),
    ensures
        times_in(g, SpecFrame::RetireConnectionId(0)) == 0,
    decreases g.len(),
{
    if g.len() > 0 {
        assert(g.last() == g[g.len() - 1]);
        assert forall|i: int| 0 <= i < g.drop_last().len() implies !((#[trigger] g.drop_last()[i]).f is RetireConnectionId) by {
            assert(g.drop_last()[i] == g[i]);
        }
        lemma_unretired(g.drop_last());
    }
}

pub proof fn lemma_heading(r: Run, i: nat)
    requires
        !r.short,
        opening(i),
        i == 16 ==> closes(r),
        bytes_good(r),
    ensures
        headed(ev_data(hist(r)[place(r, i)]), from_client(r, i)),
{
    reveal(bytes_good);
    lemma_event(r);
    lemma_holds_header(ev_data(hist(r)[place(r, i)]), key_for(r, i), gen_for(r, i) % 2 == 1, from_client(r, i));
}

/// The connection takes up datagram `i`.
proof fn lemma_run_takes(r: Run, i: nat, b: nat)
    requires
        i == 4 && b == 7 || i == 8 && b == 15 || i == 16 && b == 17 && closes(r),
        good_run(r),
        bytes_good(r),
    ensures
        takes_it(hist(r), r.cfg, life(r), place(r, i)),
{
    let n = (i - 1) as nat;
    let h = hist(r);
    lemma_turns(r);
    lemma_until_one(r, tick_of(h, place(r, i)), n);
    lemma_in_turn(r, i, b);
    lemma_open_seen(r, i, b);
    assert(upto(r, i) =~= upto(r, n).push(Act::Tick { at: tick_of(h, place(r, i)) }));
    assert(upto(r, b)[i as int] == act(r, i as int));
    lemma_taken(h, r.cfg, life(r), upto(r, i), upto(r, b), place(r, i));
    lemma_takes_it(h, r.cfg, life(r), place(r, i), upto(r, n));
}

pub proof fn lemma_not_gone(r: Run, at: int)
    requires
        r.idle ==> at < 15 + z(r),
    ensures
        !gone_by(life(r), at),
{
    assert(life(r).acts.last() == act(r, ends(r) - 1));
}

proof fn lemma_begun(r: Run)
    ensures
        born(life(r)) == 3 + z(r),
{
    assert(life(r).acts[0] == act(r, 0));
}

/// A datagram to an ID that the one connection there issued and uses.
#[verifier::spinoff_prover]
proof fn lemma_known_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, c: Seq<u8>)
    requires
        ls.len() == 1,
        dcid_of(ev_data(h[at])) == Some(c),
        names(h, cfg, ls[0], at, c),
        crate::critic::answers::version_ours(ev_data(h[at])),
        rfc_reset_dcid(ev_data(h[at])) matches Some(d) ==> d == c,
        born(ls[0]) < at && !gone_by(ls[0], at),
        issued_id(h, ls[0], c),
    ensures
        known(h, cfg, ls, at),
{
    lemma_opens_none(h, cfg, ls, at, c);
    assert(alive(h, ls, at).contains(0));
    assert(known_id(h, ls, at, c));
    reveal(known);
}

/// It names the connection, so it opens no other.
proof fn lemma_run_names(r: Run, ls: Seq<Life>, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
        bytes_good(r),
        ls.len() == 1 && ls[0] == life(r),
    ensures
        known(hist(r), r.cfg, ls, place(r, i)),
{
    let n = (i - 1) as nat;
    lemma_turns(r);
    lemma_until_one(r, tick_of(hist(r), place(r, i)), n);
    lemma_named(r, n);
    lemma_heading(r, i);
    lemma_no_name(hist(r), r.cfg, ls, place(r, i));
    lemma_not_gone(r, place(r, i));
    lemma_names_is(hist(r), r.cfg, life(r), place(r, i), upto(r, n), our_cid(r));
    crate::critic::get::opens::lemma_issued_first(r);
    lemma_begun(r);
    lemma_known_is(hist(r), r.cfg, ls, place(r, i), our_cid(r));
}

pub proof fn lemma_names_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, a: Seq<Act>, c: Seq<u8>)
    requires
        until_tick(l, tick_of(h, at)) == Some(a),
        in_use(h, cfg, l, a, c),
        !gone_by(l, at),
    ensures
        names(h, cfg, l, at, c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_received(r: Run, ls: Seq<Life>, i: nat, b: nat)
    requires
        i == 4 && b == 7 || i == 8 && b == 15 || i == 16 && b == 17 && closes(r),
        good_run(r),
        bytes_good(r),
        ls.len() == 1 && ls[0] == life(r),
    ensures
        received_fine(hist(r), r.cfg, ls, place(r, i)),
{
    lemma_run_takes(r, i, b);
    lemma_run_names(r, ls, i);
    assert(life(r).acts[0] == act(r, 0));
    lemma_received_is(hist(r), r.cfg, ls, place(r, i));
}

proof fn lemma_stray_is()
    ensures
        quic::header::rfc_header(stray(), quic::cid::LOCAL_CID_LEN as nat) is None,
        stray().len() == 1,
{
    let b = stray()[0];
    assert(b == 0x40u8);
    assert(b & 0x80 == 0) by (bit_vector)
        requires
            b == 0x40u8,
    ;
}

/// The datagram opens no connection, has a version we know or none, and is owed no Stateless Reset.
#[verifier::opaque]
pub open spec fn asks_nothing(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    !opens_conn(h, cfg, ls, at) && crate::critic::answers::version_ours(ev_data(h[at])) && rfc_reset_dcid(ev_data(h[at])) is None
}

proof fn lemma_no_packet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        ev_data(h[at]) == stray(),
    ensures
        asks_nothing(h, cfg, ls, at),
{
    lemma_stray_is();
    crate::critic::hello::lemma_no_name(h, cfg, ls, at);
    reveal(asks_nothing);
}

proof fn lemma_nothing_answered(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        asks_nothing(h, cfg, ls, at),
    ensures
        answered_ok(h, cfg, ls, at),
        !opens_conn(h, cfg, ls, at),
        !names_none(h, cfg, ls, at),
        rfc_reset_dcid(ev_data(h[at])) is None,
{
    reveal(asks_nothing);
    crate::critic::answers::lemma_no_answer(h, cfg, ls, at);
    crate::critic::answers::lemma_version_ours(h, cfg, ls, at);
}

/// A datagram that opens, names and resets nothing is owed nothing by a connection that is gone.
proof fn lemma_nothing_owed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int| 0 <= j < ls.len() ==> gone_by(#[trigger] ls[j], at) && born(ls[j]) != at,
        asks_nothing(h, cfg, ls, at),
    ensures
        received_fine(h, cfg, ls, at),
{
    reveal(received_fine);
    lemma_nothing_answered(h, cfg, ls, at);
}

proof fn lemma_idle_life(r: Run)
    requires
        r.idle,
    ensures
        gone_by(life(r), 15 + z(r)),
        born(life(r)) == 3 + z(r),
{
    assert(life(r).acts[0] == act(r, 0));
    assert(life(r).acts.last() == act(r, 16));
}

proof fn lemma_stray_came(r: Run)
    requires
        !r.short,
        r.idle,
    ensures
        ev_data(hist(r)[15 + z(r)]) == stray(),
{
    assert(hist(r)[15 + z(r)] == event(r, 15 + z(r)));
}

/// The byte that comes once the state is gone.
proof fn lemma_stray(r: Run, ls: Seq<Life>)
    requires
        !r.short,
        r.idle,
        ls.len() == 1 && ls[0] == life(r),
    ensures
        received_fine(hist(r), r.cfg, ls, 15 + z(r)),
{
    lemma_stray_came(r);
    lemma_idle_life(r);
    lemma_no_packet(hist(r), r.cfg, ls, 15 + z(r));
    lemma_nothing_owed(hist(r), r.cfg, ls, 15 + z(r));
}

/// No duty waits longer than the history has clock reads.
proof fn lemma_chances_le(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        m <= n,
    ensures
        chances(h, cfg, ls, j, m, n, d) <= n - m,
    decreases n - m,
{
    if m < n {
        lemma_chances_le(h, cfg, ls, j, m, n - 1, d);
    }
}

proof fn lemma_moves(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        clocks(h).len() < 1024,
    ensures
        forall|j: int, m: int, n: int, d: Duty| #[trigger] moves(h, cfg, ls, j, m, n, d),
{
    assert forall|j: int, m: int, n: int, d: Duty| #[trigger] moves(h, cfg, ls, j, m, n, d) by {
        if 0 <= m <= n < clocks(h).len() {
            lemma_chances_le(h, cfg, ls, j, m, n, d);
            assert(rounds(cfg, d) >= 1);
            assert(stall_turns() * rounds(cfg, d) >= stall_turns()) by (nonlinear_arith)
                requires
                    rounds(cfg, d) >= 1,
            ;
        }
    }
}

/// The datagram `h[at]` is the connection's, or answers a client that has none and shows no draw.
#[verifier::opaque]
pub open spec fn answered_for(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    &&& sent_for(h, cfg, ls, at) && retry_first(h, cfg, ls, at)
    &&& sent_by_life(ls, at) || forall|q: int| !#[trigger] reset_drew(h, cfg, at, q)
}

proof fn lemma_no_draw_shown(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> answered_for(h, cfg, ls, at),
    ensures
        resets_apart(h, cfg, ls),
        sents_for(h, cfg, ls),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
{
    reveal(answered_for);
}

/// `accounts` from its clauses.
pub proof fn lemma_accounts_each(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_fine(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        clocks(h).len() < 1024,
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_fine(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> answered_for(h, cfg, ls, at),
        woken_by(h, cfg, l),
        crate::critic::begun::one_a_turn(h),
        0 <= born(l) < h.len() && h[born(l)] is Recv,
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts(h, cfg, ls),
{
    crate::critic::begun::lemma_turn_each(h, cfg, ls);
    reveal(life_fine);
    reveal(received_fine);
    lemma_alone(h, cfg, ls);
    lemma_moves(h, cfg, ls);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies retry_first(h, cfg, ls, at) by {
        reveal(answered_for);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at) by {
        crate::critic::begun::lemma_received_begun(h, cfg, ls, at);
    }
    lemma_proved_each(h, cfg, l, ls);
}

/// The clauses over all connections, for one.
proof fn lemma_one_of_each(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        ls.len() == 1,
    ensures
        owned_once(ls),
        draws_apart(ls),
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]),
{
}

/// The proved clauses.
pub proof fn lemma_proved_each(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_ok(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> answered_for(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
        woken_by(h, cfg, l),
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
{
    lemma_one_of_each(h, cfg, ls);
    lemma_no_draw_shown(h, cfg, ls);
    lemma_life_proved(h, cfg, l);
    crate::critic::retried::lemma_proved(h, cfg, l, ls);
    lemma_recovery_is(h, cfg, l, ls);
}

/// The same, when every datagram is the connection's.
pub proof fn lemma_accounts_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_fine(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        clocks(h).len() < 1024,
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_fine(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> exists|i: int| 0 <= i < l.acts.len() && takes(#[trigger] l.acts[i], at),
        woken_by(h, cfg, l),
        crate::critic::begun::one_a_turn(h),
        0 <= born(l) < h.len() && h[born(l)] is Recv,
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts(h, cfg, ls),
{
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies answered_for(h, cfg, ls, at) by {
        lemma_sent_alone(h, cfg, l, ls, at);
        reveal(answered_for);
    }
    lemma_accounts_each(h, cfg, l, ls);
}

/// The proved clauses on loss recovery.
pub proof fn lemma_recovery_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_ok(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        woken_by(h, cfg, l),
    ensures
        recovery_proved(h, cfg, ls),
{
    assert(decided_once(h, ls[0]) && rulings_kept(h, cfg, ls[0])) by {
        crate::critic::decided::lemma_life_decided(h, cfg, l);
        crate::critic::decided::lemma_life_ruled(h, cfg, l);
    }
    crate::critic::decided::lemma_life_used(h, cfg, l);
    crate::critic::decided::lemma_life_let(h, cfg, l);
    crate::critic::fits::lemma_life_fits(h, cfg, l);
    crate::critic::rests::lemma_life_rests(h, cfg, l);
    lemma_rests_anywhere_too(h, cfg, l);
    lemma_recovery_one(h, cfg, ls);
}

proof fn lemma_recovery_one(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        ls.len() == 1,
        decided_once(h, ls[0]),
        rulings_kept(h, cfg, ls[0]),
        probes_let(h, cfg, ls[0]),
        crate::stay_sent::windows_fit(h, cfg, ls[0]),
        grows_met(h, cfg, ls[0]),
        gone_waited(h, cfg, ls[0]),
        gone_kept(h, cfg, ls[0]),
        gone_took(h, cfg, ls[0]),
        woken_by(h, cfg, ls[0]),
        rests(h, cfg, ls[0]),
        rests_anywhere(h, cfg, ls[0]),
    ensures
        recovery_proved(h, cfg, ls),
{
    hide(decided_once);
    assert forall|j: int| 0 <= j < ls.len() implies #[trigger] ls[j] == ls[0] by {}
    assert forall|j: int, x: Addr| 0 <= j < ls.len() && #[trigger] one_address(h, ls[j], x) implies crate::fits_run::all_fits(h, cfg, ls[j], x, ls[j].acts) by {
        reveal(crate::stay_sent::windows_fit);
    }
}

/// The proved clauses of the one life.
pub open spec fn life_proved(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& life_timed(h, l) && numbers_rise(h, l) && credit_kept(h, cfg, l) && causes_kept(h, l) && ids_numbered(h, l) && close_last(l)
    &&& closes_known(h, cfg, l) && closes_first(h, cfg, l) && closes_timely(h, cfg, l) && errors_end(h, cfg, l) && theirs_last(h, cfg, l) && resets_last(l) && gone_known(h, cfg, l)
    &&& dgrams_sealed(h, cfg, l)
    &&& tokens_ok(h, cfg, l) && ids_drawn_for(h, l)
    &&& goaways_ok(h, l)
    &&& room_kept(h, l) && amp_kept(h, cfg, l) && echoes_kept(h, l) && closes_kept(h, l) && decided_once(h, l)
    &&& crate::rested::acts_rested(h, l) && crate::client_reset::acts_reset(h, cfg, l)
    &&& crate::spent::dgrams_unspent(h, cfg, l) && stays_home(h, l)
    &&& reads_heard(h, l) && replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && crypto_given(h, cfg, l)
    &&& crate::tp_ids::params_plain(cfg) ==> params_told(h, cfg, l)
    &&& refused_live(h, cfg, l)
}

proof fn lemma_life_given(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        life_timed(h, l),
        tokens_ok(h, cfg, l),
        ids_drawn_for(h, l),
{
    hide(act_ok);
}

pub proof fn lemma_life_proved(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
    ensures
        life_proved(h, cfg, l),
{
    hide(life_ok);
    lemma_life_given(h, cfg, l);
    crate::critic::goaway::lemma_life_goaways(h, cfg, l);
    crate::critic::rested::lemma_life_rested(h, cfg, l);
    crate::critic::client_reset::lemma_life_reset(h, cfg, l);
    crate::critic::decided::lemma_life_decided(h, cfg, l);
    crate::critic::room::lemma_life_room(h, cfg, l);
    crate::critic::amp::lemma_life_amp(h, cfg, l);
    crate::critic::homes::lemma_life_home(h, cfg, l);
    crate::critic::reads::lemma_life_reads(h, cfg, l);
    crate::critic::owed::lemma_life_owed(h, cfg, l);
    crate::critic::spoken::lemma_life_spoken(h, cfg, l);
    crate::critic::spoken::lemma_life_given(h, cfg, l);
    crate::critic::sourced::lemma_life_params(h, cfg, l);
    crate::critic::numbers::lemma_life_numbers(h, cfg, l);
    crate::critic::sealed::lemma_life_sealed(h, cfg, l);
    crate::critic::spent::lemma_life_unspent(h, cfg, l);
    crate::critic::credit::lemma_life_credit(h, cfg, l);
    crate::critic::causes::lemma_life_causes(h, cfg, l);
    crate::critic::closes::lemma_life_closes(h, cfg, l);
    crate::critic::timely::lemma_life_timely(h, cfg, l);
    crate::critic::refused::lemma_life_refused(h, cfg, l);
    crate::critic::closes::lemma_life_ends(h, cfg, l);
    crate::critic::closes::lemma_life_theirs(h, cfg, l);
    crate::critic::closes::lemma_life_resets(h, cfg, l);
    crate::critic::id_nums::lemma_life_ids(h, cfg, l);
    crate::critic::echoes::lemma_life_echoes(h, cfg, l);
    crate::critic::drops::lemma_life_again(h, cfg, l);
}

/// The proved clauses, when every datagram is the connection's.
pub proof fn lemma_proved_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_ok(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        begins_with(h, cfg),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> exists|i: int| 0 <= i < l.acts.len() && takes(#[trigger] l.acts[i], at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
        woken_by(h, cfg, l),
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
{
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies answered_for(h, cfg, ls, at) by {
        lemma_sent_alone(h, cfg, l, ls, at);
        reveal(answered_for);
    }
    lemma_proved_each(h, cfg, l, ls);
}

proof fn lemma_sent_alone(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, at: int)
    requires
        ls.len() == 1 && ls[0] == l,
        exists|i: int| 0 <= i < l.acts.len() && takes(#[trigger] l.acts[i], at),
    ensures
        sent_by_life(ls, at),
        sent_for(h, cfg, ls, at) && retry_first(h, cfg, ls, at),
{
    let i = choose|i: int| 0 <= i < l.acts.len() && takes(#[trigger] l.acts[i], at);
    assert(takes(ls[0].acts[i], at));
}

/// Each of its datagrams is the only one of its turn.
#[verifier::spinoff_prover]
proof fn lemma_good_turns(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        crate::critic::begun::one_a_turn(hist(r)),
        born(life(r)) == 3 + z(r),
{
    reveal(crate::critic::begun::one_a_turn);
    lemma_event(r);
    lemma_kinds(r);
    assert(life(r).acts[0] == act(r, 0));
}

/// Its packets all have the spin bit zero, and no RESET_STREAM.
proof fn lemma_good_flat(r: Run)
    ensures
        dgrams_spun(life(r)),
        resets_unreplied(life(r)),
{
    crate::critic::asked::lemma_flat_spun(life(r));
    crate::critic::asked::lemma_never_reset(life(r));
}

/// The run's close is its last act, and its first close.
#[verifier::spinoff_prover]
proof fn lemma_good_close(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        close_last(life(r)),
        closes_first(hist(r), r.cfg, life(r)) && crate::critic::first::none_piled(hist(r), r.cfg, life(r)),
        takes(life(r).acts[2], 4 + z(r)) && takes(life(r).acts[6], 8 + z(r)) && takes(life(r).acts[13], 12 + z(r)),
        lossy(r) ==> takes(life(r).acts[19], 15 + z(r)),
{
    let h = hist(r);
    let l = life(r);
    lemma_life(r);
    lemma_one_clock(r);
    lemma_clocks_le(h);
    lemma_event(r);
    lemma_kinds(r);
    assert(takes(l.acts[2], 4 + z(r)) && takes(l.acts[6], 8 + z(r)) && takes(l.acts[13], 12 + z(r)));
    assert(lossy(r) ==> takes(l.acts[19], 15 + z(r)));
    lemma_good_last(r);
    lemma_good_first(r);
}

/// ... it is the last.
#[verifier::spinoff_prover]
proof fn lemma_good_last(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        close_last(life(r)),
{
    let h = hist(r);
    let l = life(r);
    lemma_life(r);
    lemma_one_clock(r);
    lemma_clocks_le(h);
    lemma_event(r);
    lemma_kinds(r);
        let n: nat = if lossy(r) { 19 } else { 16 };
        if lossy(r) {
            crate::critic::get::lost::lemma_tail_open(r);
        } else {
            crate::critic::get::state::lemma_still_open(r, 16);
        }
        assert(l.acts.take(n as int) =~= upto(r, n));
        crate::critic::shut::lemma_open_last(h, l, n as int);
}

/// ... and no close stands before it.
#[verifier::spinoff_prover]
proof fn lemma_good_first(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        closes_first(hist(r), r.cfg, life(r)) && crate::critic::first::none_piled(hist(r), r.cfg, life(r)),
{
    let h = hist(r);
    let l = life(r);
    lemma_life(r);
    lemma_one_clock(r);
    lemma_clocks_le(h);
    lemma_event(r);
    lemma_kinds(r);
        let n: nat = if lossy(r) { 19 } else { 16 };
        if lossy(r) {
            crate::critic::get::lost::lemma_tail_open(r);
            let ps = l.acts[19]->Sent_ps;
            assert(ps == just(o_again(r)));
            assert forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() implies !(#[trigger] ps[m].frames[x] is ConnectionClose) by {
                assert(m == 0 && x == 0);
            }
        } else {
            crate::critic::get::state::lemma_still_open(r, 16);
        }
        assert(l.acts.take(n as int) =~= upto(r, n));
        crate::critic::first::lemma_open_first(h, r.cfg, l, n as int);
}

/// The whole run, on the wire and in between.
pub proof fn lemma_good_get(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
        waited(r),
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
{
    let h = hist(r);
    let l = life(r);
    let ls = Seq::empty().push(l);
    lemma_life(r);
    lemma_one_clock(r);
    lemma_clocks_le(h);
    lemma_event(r);
    lemma_kinds(r);
    lemma_birth(r, ls);
    lemma_received(r, ls, 4, 7);
    lemma_received(r, ls, 8, 15);
    if r.idle {
        lemma_stray(r, ls);
    } else if !r.lost {
        lemma_received(r, ls, 16, 17);
    }
    lemma_good_close(r);
    if r.asked is Some {
        crate::critic::get::asked::lemma_asked(r, ls);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies answered_for(h, r.cfg, ls, at) by {
        if at != 4 || r.asked is None {
            lemma_sent_alone(h, r.cfg, l, ls, at);
            reveal(answered_for);
        }
    }
    crate::critic::slept::lemma_good_woken(r);
    crate::critic::gone::lemma_good_gone(r);
    lemma_good_turns(r);
    lemma_good_flat(r);
    lemma_accounts_each(h, r.cfg, l, ls);
}

} // verus!
