//! What of `received_ok`'s clause on the client's Stateless Reset (`reset_seen`, RFC 9000 §10.3.1) is not proved: `reset_out::all_resets_heard` and
//! `own_reset::all_own_resets_heard` say it of the server's own lives but for the datagrams of `reset_corner`, and here that is brought to the lives with loss recovery's acts and to the
//! master's own words. `assembly::unproved` asks for `reset_seen` of the corners alone (carryover cl-reset-corners).
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::moved_over::over_moved;

use crate::blind::*;
use crate::blind_recv::*;
use crate::blind_rest::*;
use crate::credit::bare;
use crate::tokens_here::lemma_blind_had;
use crate::client_reset::acts_reset;
use crate::master::*;
use crate::own_reset::*;
use crate::heard_out::brought;
use crate::packets_left::{lemma_had_in_turn, lemma_room};
use crate::lives::ticks_ok;
use crate::reset_out::*;
use crate::strip::*;
use crate::theorem::*;
use quic::frame::SpecFrame;
use quic::rfc_cids::contradicts;

verus! {

/// Where nothing is proved of a Stateless Reset for life `j` in `h[at]`: the datagram's first bytes name a connection there, but not life `j` alone
/// (`names_no_other`). A connection that was over is no corner (`over_by`), and neither is a token that was retired or contradicted: then
/// `reset_seen` asks nothing (`lemma_token_then`); nor is a token the client gave another connection for that address too (`given_to_another`,
/// the statement's own excuse).
pub open spec fn reset_corner(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int) -> bool {
    !(names_nobody(h, ls, at) || names_no_other(h, ls, at, j))
}

/// `reset_seen` asks something of the datagram: by all that the connection had done when it came, it ends in a token it must take.
pub open spec fn reset_asked(h: Seq<Ev>, l: Life, at: int) -> bool {
    exists|m: int| #[trigger] had_all_by(l, at, m) && is_reset_uncontradicted(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at]))
}

/// The frames sent by a start of the acts are a start of theirs.
proof fn lemma_outs_start(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
    ensures
        frames_out(h, a.take(i)).is_prefix_of(frames_out(h, a)),
    decreases a.len(),
{
    if i < a.len() {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_outs_start(h, b, i);
        assert(frames_out(h, b).is_prefix_of(frames_out(h, a)));
    } else {
        assert(a.take(i) =~= a);
    }
}

proof fn lemma_ins_start(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
    ensures
        frames_in(h, a.take(i)).is_prefix_of(frames_in(h, a)),
    decreases a.len(),
{
    if i < a.len() {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_ins_start(h, b, i);
        assert(frames_in(h, b).is_prefix_of(frames_in(h, a)));
    } else {
        assert(a.take(i) =~= a);
    }
}

proof fn lemma_times_start(fs: Seq<Fr>, gs: Seq<Fr>, f: SpecFrame)
    requires
        fs.is_prefix_of(gs),
    ensures
        times_in(fs, f) <= times_in(gs, f),
    decreases gs.len(),
{
    if fs.len() < gs.len() {
        assert(fs.is_prefix_of(gs.drop_last()));
        lemma_times_start(fs, gs.drop_last(), f);
    } else {
        assert(fs =~= gs);
    }
}

/// A token that the acts `a` take, a start `b` of them takes too that sent to every ID they sent to: what `b` lacks is the frame of no ID it sent to,
/// and what retires or contradicts an ID stays.
#[verifier::spinoff_prover]
proof fn lemma_token_start(h: Seq<Ev>, a: Seq<Act>, e: int, d: Seq<u8>, to: Addr)
    requires
        0 <= e <= a.len(),
        is_reset_uncontradicted(h, a, d, to),
        sent_known(h, a.take(e)),
        forall|n: int, c: Seq<u8>| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, to) ==> n < e,
    ensures
        token_alone(h, a.take(e), d, to),
{
    let (b, g) = (a.take(e), frames_in(h, a));
    let gb = frames_in(h, b);
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token
        == d.skip(d.len() - 16) && !we_retired(h, a, seq) && (exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to))
        && !contradicts(first_scid(a), g.map_values(|x: Fr| x.f), seq, cid, reset_token));
    let (seq, cid, t) = (g[i].f->NewConnectionId_seq, g[i].f->NewConnectionId_cid, g[i].f->reset_token);
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to);
    assert(b[n] == a[n]);
    assert(first_scid(b) == first_scid(a));
    lemma_ins_start(h, a, e);
    lemma_outs_start(h, a, e);
    let all = bare(g);
    assert(all =~= g.map_values(|x: Fr| x.f));
    // an ID sent to is the client's by then, and not its first, which every frame contradicts
    assert(theirs(gb, b, cid)) by {
        reveal(sent_known);
        assert(sent_with(h, b[n], cid, to));
    }
    assert(cid != first_scid(a)) by {
        assert(quic::rfc_cids::gave(first_scid(a), all, 0, first_scid(a), None));
    }
    let k = choose|k: int| 0 <= k < gb.len() && ((#[trigger] gb[k]).f matches SpecFrame::NewConnectionId { cid: c, .. } && c == cid);
    assert(gb[k] == g[k] && all[k] == g[k].f);
    let (s0, t0) = (gb[k].f->NewConnectionId_seq, gb[k].f->reset_token);
    assert(quic::rfc_cids::gives(all[k], s0, cid, t0));
    assert(quic::rfc_cids::gave(first_scid(a), all, s0, cid, Some(t0)));
    assert(s0 == seq && t0 == t);
    assert(!we_retired(h, b, seq)) by {
        lemma_times_start(frames_out(h, b), frames_out(h, a), SpecFrame::RetireConnectionId(seq));
        if exists|x: int| 0 <= x < gb.len() && ((#[trigger] gb[x]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq
            < retire_prior_to) {
            let x = choose|x: int| 0 <= x < gb.len() && ((#[trigger] gb[x]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq
                < retire_prior_to);
            assert(gb[x] == g[x]);
        }
    }
    assert(!contradicts(first_scid(b), bare(gb), seq, cid, t)) by {
        assert forall|s1: u64, c1: Seq<u8>, t1: Option<Seq<u8>>| #[trigger] quic::rfc_cids::gave(first_scid(b), bare(gb), s1, c1, t1) implies
            quic::rfc_cids::gave(first_scid(a), all, s1, c1, t1) by {
            if !(s1 == 0 && c1 == first_scid(b) && t1 is None) {
                let x = choose|x: int| 0 <= x < bare(gb).len() && t1 is Some && quic::rfc_cids::gives(#[trigger] bare(gb)[x], s1, c1, t1->0);
                assert(bare(gb)[x] == all[x]);
            }
        }
    }
    assert(token_at(h, b, d, to, k)) by {
        assert(sent_with(h, b[n], cid, to));
    }
    reveal(token_alone);
}

/// What `reset_seen` asks by, the connection had when the server took the datagram up: of any view `e` that it had by then.
#[verifier::spinoff_prover]
proof fn lemma_token_then(h: Seq<Ev>, l: Life, at: int, e: int)
    requires
        had_by(l, at, e),
        reset_asked(h, l, at),
        sent_known(h, l.acts.take(e)),
    ensures
        token_alone(h, l.acts.take(e), ev_data(h[at]), ev_peer(h[at])),
{
    let (d, to) = (ev_data(h[at]), ev_peer(h[at]));
    let m = choose|m: int| #[trigger] had_all_by(l, at, m) && is_reset_uncontradicted(h, l.acts.take(m), d, to);
    let a = l.acts.take(m);
    assert(e <= m) by {
        if m < e {
            assert(before(l.acts[m], at) || l.acts[m] is Tls);
        }
    }
    assert(a.take(e) =~= l.acts.take(e));
    assert forall|n: int, c: Seq<u8>| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, to) implies n < e by {
        assert(a[n] == l.acts[n]);
        assert(before(l.acts[n], at) || l.acts[n] is Tls);
    }
    lemma_token_start(h, a, e, d, to);
}

/// Loss recovery's acts are none of those that `token_not` reads.
#[verifier::spinoff_prover]
proof fn lemma_token_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, to: Addr)
    requires
        alike(l, m, a, b),
    ensures
        sent_known(h, a) ==> sent_known(h, b),
        token_alone(h, b, d, to) ==> token_alone(h, a, d, to),
{
    lemma_folds(h, cfg, l, m, a, b);
    if sent_known(h, a) {
        assert forall|n: int, c: Seq<u8>, x: Addr| 0 <= n < b.len() && #[trigger] sent_with(h, b[n], c, x) implies theirs(frames_in(h, b), b, c) by {
            let k = lemma_act_in(b, a, n);
            assert(sent_with(h, a[k], c, x));
            reveal(sent_known);
        }
        reveal(sent_known);
    }
    if token_alone(h, b, d, to) {
        reveal(token_alone);
        let i = choose|i: int| #[trigger] token_at(h, b, d, to, i);
        let cid = frames_in(h, b)[i].f->NewConnectionId_cid;
        let n = choose|n: int| 0 <= n < b.len() && #[trigger] sent_with(h, b[n], cid, to);
        let k = lemma_act_in(b, a, n);
        assert(sent_with(h, a[k], cid, to));
        assert(token_at(h, a, d, to, i));
    }
}

/// So a view that has no token to take, of the lives without loss recovery's acts, is of a datagram that asks nothing of the life with them.
#[verifier::spinoff_prover]
proof fn lemma_not_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, n: int)
    requires
        same_life(l, m),
        had_by(l, at, n),
        token_not(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at])),
    ensures
        !reset_asked(h, m, at),
{
    let (d, to) = (ev_data(h[at]), ev_peer(h[at]));
    let e = lemma_blind_had(l, m, at, n);
    lemma_token_alike(h, cfg, l, m, l.acts.take(n), m.acts.take(e), d, to);
    if reset_asked(h, m, at) {
        lemma_token_then(h, m, at, e);
    }
}

pub proof fn lemma_clock_next(h: Seq<Ev>, at: int)
    ensures
        next_clock(h, at) > at,
    decreases h.len() - at,
{
    if !(at + 1 >= h.len() || h[at + 1] is Clock) {
        lemma_clock_next(h, at + 1);
    }
}

pub proof fn lemma_clock_before(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        0 <= tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_clock_before(h, at - 1);
    }
}

/// The last clock read is no earlier than any.
proof fn lemma_last_read(a: Seq<Act>, n: int, t: int)
    requires
        0 <= n < a.len(),
        a[n] == (Act::Tick { at: t }),
        forall|i: int, j: int| 0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick { at: b } ==> at < b)),
    ensures
        last_tick(a) matches Some(b) && t <= b,
    decreases a.len(),
{
    if !(a.last() is Tick) {
        let b = a.drop_last();
        assert(b[n] == a[n]);
        assert forall|i: int, j: int| 0 <= i < j < b.len() implies ((#[trigger] b[i]) matches Act::Tick { at } ==> ((#[trigger] b[j]) matches Act::Tick { at: c }
            ==> at < c)) by {
            assert(b[i] == a[i] && b[j] == a[j]);
        }
        lemma_last_read(b, n, t);
    } else if n < a.len() - 1 {
        assert(a[n] is Tick && a[a.len() - 1] is Tick);
    }
}

/// A `Reset` by `h[at]` is among the acts of that datagram's turn, and ends the connection.
#[verifier::spinoff_prover]
proof fn lemma_reset_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, e: int)
    requires
        life_timed(h, l),
        acts_reset(h, cfg, l),
        0 <= at,
        0 <= e < l.acts.len(),
        l.acts[e] == (Act::Reset { at }),
    ensures
        ending(h, cfg, l, in_turn(h, l, at)),
{
    let (b, t) = (in_turn(h, l, at), next_clock(h, at));
    assert(b == l.acts || e < b.len() && b == l.acts.take(b.len() as int)) by {
        if until_tick(l, t) is Some {
            let n = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
            if n < e {
                let a = l.acts.take(e);
                assert(this_turns(h, a, at)) by {
                    reveal(acts_reset);
                }
                assert(a[n] == l.acts[n]);
                assert forall|i: int, j: int| 0 <= i < j < a.len() implies ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches
                    Act::Tick { at: c } ==> at < c)) by {
                    assert(a[i] == l.acts[i] && a[j] == l.acts[j]);
                }
                lemma_last_read(a, n, t);
                lemma_clock_next(h, at);
                lemma_clock_before(h, at);
            }
        }
    }
    assert(b[e] is Reset);
    assert(was_reset(b));
}

/// A life that was over when the datagram came is so with loss recovery's acts, among those of the turn.
#[verifier::spinoff_prover]
proof fn lemma_was_over_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, n: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        had_by(l, at, n),
        over_moved(h, cfg, l, m, n, at),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at),
{
    let e = crate::tokens_here::lemma_blind_given(h, cfg, l, m, at, n);
    lemma_had_in_turn(h, m, at, at, e);
    reveal(over_by);
}

/// One life: outside the corners the datagram ended it, or it was over, by the acts with loss recovery's too.
#[verifier::spinoff_prover]
proof fn lemma_one_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, m: Life, at: int, j: int)
    requires
        same_life(ls[j], m),
        life_timed(h, ls[j]),
        life_timed(h, m),
        acts_reset(h, cfg, m),
        0 <= at,
        reset_heard(h, cfg, ls[j], m, at),
        until_tick(m, tick_of(h, at)) is Some && !gone_by(m, at),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at) || ending(h, cfg, m, in_turn(h, m, at)) || !reset_asked(h, m, at),
{
    let l = ls[j];
    lemma_blind_until(l, m, tick_of(h, at));
    lemma_blind_ends(h, l, m);
    reveal(reset_heard);
    let n = choose|n: int| #[trigger]
        there_by(h, l, at, n) && had_by(l, at, n) && (over_moved(h, cfg, l, m, n, at) || token_not(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at]))
            || reset_then(l, n, at));
    if over_moved(h, cfg, l, m, n, at) {
        lemma_was_over_by(h, cfg, l, m, at, n);
    } else if token_not(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at])) {
        lemma_not_asked(h, cfg, l, m, at, n);
    } else {
        assert(0 <= n) by {
            assert(there_by(h, l, at, n));
        }
        lemma_reset_in(h, cfg, l, m, at, n);
    }
}

/// The same where the life can decrypt no packet of the datagram: it takes datagrams from where this one came, so that is no way out.
#[verifier::spinoff_prover]
proof fn lemma_own_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, m: Life, at: int, j: int)
    requires
        same_life(ls[j], m),
        ticks_ok(h, ls[j]),
        life_timed(h, ls[j]),
        life_timed(h, m),
        acts_reset(h, cfg, m),
        0 <= at,
        own_heard(h, cfg, ls[j], m, at),
        until_tick(m, tick_of(h, at)) is Some && !gone_by(m, at),
        takes_from(h, until_tick(m, tick_of(h, at))->0, ev_peer(h[at])),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at) || ending(h, cfg, m, in_turn(h, m, at)) || !reset_asked(h, m, at),
{
    let l = ls[j];
    lemma_blind_until(l, m, tick_of(h, at));
    lemma_blind_ends(h, l, m);
    reveal(own_heard);
    let n = choose|n: int| #[trigger]
        there_by(h, l, at, n) && had_by(l, at, n) && (over_moved(h, cfg, l, m, n, at) || (!takes_from(h, l.acts.take(n), ev_peer(h[at])) && exists|e: int| #[trigger]
        brought(h, l, at, n, e)) || token_not(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at])) || reset_then(l, n, at));
    if !takes_from(h, l.acts.take(n), ev_peer(h[at])) && exists|e: int| #[trigger] brought(h, l, at, n, e) {
        let e = choose|e: int| #[trigger] brought(h, l, at, n, e);
        lemma_room(h, l, m, at, n, e);
        assert(false);
    }
    if over_moved(h, cfg, l, m, n, at) {
        lemma_was_over_by(h, cfg, l, m, at, n);
    } else if token_not(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at])) {
        lemma_not_asked(h, cfg, l, m, at, n);
    } else {
        lemma_reset_in(h, cfg, l, m, at, n);
    }
}

/// A `Reset` of the life is one of the life with loss recovery's acts, and ends it.
#[verifier::spinoff_prover]
proof fn lemma_reset_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, n: int)
    requires
        same_life(l, m),
        life_timed(h, m),
        acts_reset(h, cfg, m),
        0 <= at,
        0 <= n,
        reset_then(l, n, at),
    ensures
        ending(h, cfg, m, in_turn(h, m, at)),
{
    let e = choose|e: int| n <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at });
    assert(strip(l.acts) == strip(m.acts)) by {
        reveal(same_life);
    }
    let k = lemma_act_in(l.acts, m.acts, e);
    lemma_reset_ends(h, cfg, m, at, k);
}

/// A packet that a life decrypted, it decrypted with loss recovery's acts among its own.
#[verifier::spinoff_prover]
proof fn lemma_same_opened(ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        opened_by_one(ls, at),
    ensures
        opened_by_one(ms, at),
{
    let (j, i) = choose|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && match ls[j].acts[i] {
        Act::Opened { at: n, .. } => n == at,
        Act::Refused { at: n, .. } => n == at,
        _ => false,
    };
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(strip(ls[j].acts) == strip(ms[j].acts)) by {
        reveal(same_life);
    }
    let k = lemma_act_in(ls[j].acts, ms[j].acts, i);
    assert(blank(ms[j].acts[k]) == blank(ls[j].acts[i]));
    assert(match ms[j].acts[k] {
        Act::Opened { at: n, .. } => n == at,
        Act::Refused { at: n, .. } => n == at,
        _ => false,
    });
}

/// What one connection was given stays so with loss recovery's acts among its own.
#[verifier::spinoff_prover]
proof fn lemma_same_given(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        same_lives(ls, ms),
        given_to_another(h, ls, at, j),
    ensures
        given_to_another(h, ms, at, j),
{
    let (i, n, f) = choose|i: int, n: int, f: int| 0 <= i < ls.len() && i != j && #[trigger] token_given_at(h, ls[i], at, n, f);
    assert(ls.len() == ms.len() && same_life(ls[i], ms[i])) by {
        reveal(same_lives);
    }
    let (a, b) = (ls[i].acts, ms[i].acts);
    assert(strip(a) == strip(b)) by {
        reveal(same_life);
    }
    let cid = a[n]->Opened_p.frames[f]->NewConnectionId_cid;
    let m = choose|m: int| 0 <= m < a.len() && before(a[m], at) && #[trigger] sent_with(h, a[m], cid, ev_peer(h[at]));
    let n2 = lemma_act_in(a, b, n);
    let m2 = lemma_act_in(a, b, m);
    assert(before(blank(b[m2]), at) == before(b[m2], at) && before(blank(a[m]), at) == before(a[m], at));
    assert(sent_with(h, b[m2], cid, ev_peer(h[at])));
    assert(token_given_at(h, ms[i], at, n2, f));
}

/// **`reset_seen` of every life but in the corners**: `ms` are the lives `ls` with loss recovery's acts among them.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_resets_heard(h, cfg, ls, ms),
        all_own_resets_heard(h, cfg, ls, ms),
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]) && acts_reset(h, cfg, ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ms.len(),
        !unlucky_turn(h, ms, at),
        until_tick(ms[j], tick_of(h, at)) is Some && !gone_by(ms[j], at),
        takes_from(h, until_tick(ms[j], tick_of(h, at))->0, ev_peer(h[at])),
        ticks_ok(h, ls[j]),
        !reset_corner(h, cfg, ls, at, j),
    ensures
        opened_by_one(ms, at) || reset_seen(h, cfg, ms[j], in_turn(h, ms[j], at), at) || given_to_another(h, ms, at, j),
{
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    if names_nobody(h, ls, at) {
        assert(reset_heard(h, cfg, ls[j], ms[j], at) || given_to_another(h, ls, at, j)) by {
            reveal(all_resets_heard);
            assert(h[at] is Recv && ls[j] == ls[j]);
        }
        if given_to_another(h, ls, at, j) {
            lemma_same_given(h, ls, ms, at, j);
        } else {
            lemma_one_heard(h, cfg, ls, ms[j], at, j);
        }
    } else {
        assert(own_heard(h, cfg, ls[j], ms[j], at) || opened_by_one(ls, at) || given_to_another(h, ls, at, j)) by {
            reveal(all_own_resets_heard);
            assert(h[at] is Recv && ls[j] == ls[j]);
        }
        if given_to_another(h, ls, at, j) {
            lemma_same_given(h, ls, ms, at, j);
        } else if own_heard(h, cfg, ls[j], ms[j], at) {
            lemma_own_met(h, cfg, ls, ms[j], at, j);
        } else {
            lemma_same_opened(ls, ms, at);
        }
    }
}

/// And of a datagram whose first bytes name another connection, which was not left to that one: the connection was told (`Unit::Told`).
#[verifier::spinoff_prover]
pub proof fn lemma_behind_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_behind_heard(h, cfg, run, units, ls, ms),
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]) && acts_reset(h, cfg, ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ms.len(),
        !unlucky_turn(h, ms, at),
        until_tick(ms[j], tick_of(h, at)) is Some && !gone_by(ms[j], at),
        takes_from(h, until_tick(ms[j], tick_of(h, at))->0, ev_peer(h[at])),
        ticks_ok(h, ls[j]),
        !told_left(run, units, at),
    ensures
        opened_by_one(ms, at) || reset_seen(h, cfg, ms[j], in_turn(h, ms[j], at), at) || given_to_another(h, ms, at, j),
{
    hide(told_left);
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    assert(own_heard(h, cfg, ls[j], ms[j], at) || opened_by_one(ls, at) || given_to_another(h, ls, at, j)) by {
        reveal(all_behind_heard);
        assert(h[at] is Recv && ls[j] == ls[j]);
    }
    if own_heard(h, cfg, ls[j], ms[j], at) {
        lemma_own_met(h, cfg, ls, ms[j], at, j);
    } else if opened_by_one(ls, at) {
        lemma_same_opened(ls, ms, at);
    } else {
        lemma_same_given(h, ls, ms, at, j);
    }
}

} // verus!
