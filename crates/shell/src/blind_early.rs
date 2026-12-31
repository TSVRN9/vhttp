//! More of `master::accounts_proved` that reads nothing of loss recovery's acts (blind_rest.rs): why a packet was refused with KEY_UPDATE_ERROR
//! (`update_early`, `keys_crossed`), what a client's Stateless Reset needs (`client_reset::acts_reset`), and that no datagram goes once a key or
//! the packet numbers are spent (`spent::dgrams_unspent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
#[cfg(verus_keep_ghost)]
use crate::beside::done_at;
#[cfg(verus_keep_ghost)]
use crate::client_reset::{acts_reset, acts_reset_beside, reset_shut_beside};
#[cfg(verus_keep_ghost)]
use crate::tabled::done_posn;
#[cfg(verus_keep_ghost)]
use crate::moved_over::{lemma_reason_carried, said_from};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::spent::{dgrams_unspent, unspent};
use crate::strip::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::ku_close_at;
use quic::codes::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// A packet that came under some keys did so in both.
proof fn lemma_came(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, g: nat, pn: u64)
    requires
        alike(l, m, a, b),
        came_under(h, cfg, l, a, at, g, pn),
    ensures
        came_under(h, cfg, m, b, at, g, pn),
{
    hide(authentic);
    let (off, seen) = choose|off: nat, seen: nat| #[trigger] came_there(h, cfg, l, a, at, off, seen, g, pn);
    let s = lemma_authentic(h, cfg, l, m, a, b, at, off, seen, g);
    let k = PacketKind::OneRtt;
    assert(Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(
        3,
        |i: int| if i == space_idx(k) { keys_of(h, cfg, m, b, k, g) } else { None },
    ));
    assert(came_there(h, cfg, m, b, at, off, s, g, pn));
}

/// An acknowledgment sent under a generation's keys was sent in both, after the same packets.
proof fn lemma_acked_before(a: Seq<Act>, b: Seq<Act>, n: nat, at: int)
    requires
        strip(a) == strip(b),
        acked_before(a, n, at),
    ensures
        acked_before(b, n, at),
{
    let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
        0 <= i < a.len() && a[i] is Sent && a[i]->Sent_at < at && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
            && a[i]->Sent_gens[j] == n && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
            && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
    let u = lemma_place(b, a, i);
    let v = lemma_place(b, a, r);
    lemma_place_order(b, a, r, i, v, u);
    assert(b[u] == a[i]);
    assert(b[u]->Sent_ps[j].frames[m] == a[i]->Sent_ps[j].frames[m]);
    assert(b[v]->Opened_p == a[r]->Opened_p && b[v] is Opened && b[v]->Opened_gen == n);
}

/// So it is of why the server closed with KEY_UPDATE_ERROR.
#[verifier::spinoff_prover]
pub proof fn lemma_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        update_early(h, cfg, l, a) ==> update_early(h, cfg, m, b),
        keys_crossed(h, cfg, l, a) ==> keys_crossed(h, cfg, m, b),
{
    hide(came_under);
    hide(acked_before);
    hide(authentic);
    if update_early(h, cfg, l, a) {
        let (at, g, pn) = choose|at: int, g: nat, pn: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && g > 1 && !acked_before(a, (g - 1) as nat, at)
            && exists|x: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat);
        let (x, off, seen) = choose|x: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat);
        lemma_came(h, cfg, l, m, a, b, at, g, pn);
        let s = lemma_authentic(h, cfg, l, m, a, b, x, off, seen, (g - 1) as nat);
        if acked_before(b, (g - 1) as nat, at) {
            lemma_acked_before(b, a, (g - 1) as nat, at);
        }
        assert(authentic(h, cfg, m, b, x, off, s, (g - 1) as nat));
    }
    if keys_crossed(h, cfg, l, a) {
        let (at, g, pn, x, f, n) = choose|at: int, g: nat, pn: u64, x: int, f: nat, n: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn)
            && #[trigger] came_under(h, cfg, l, a, x, f, n) && f < g && n > pn;
        lemma_came(h, cfg, l, m, a, b, at, g, pn);
        lemma_came(h, cfg, l, m, a, b, x, f, n);
    }
}

/// An ACK under old keys for a packet under newer ones came in both.
pub proof fn lemma_old_ack(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        old_ack(a),
    ensures
        old_ack(b),
{
    let (i, j, r, m) = choose|i: int, j: int, r: int, m: int| #![trigger a[i]->Sent_ps[j], a[r]->Opened_p.frames[m]]
        0 <= i < r < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[r] is Opened
            && a[r]->Opened_p.kind is OneRtt && a[r]->Opened_gen < a[i]->Sent_gens[j] && 0 <= m < a[r]->Opened_p.frames.len() && (
        a[r]->Opened_p.frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[i]->Sent_ps[j].pn));
    let u = lemma_place(b, a, i);
    let v = lemma_place(b, a, r);
    lemma_place_order(b, a, i, r, u, v);
    assert(b[u] == a[i] && b[u]->Sent_ps[j] == a[i]->Sent_ps[j]);
    assert(b[v] is Opened && b[v]->Opened_p.frames[m] == a[r]->Opened_p.frames[m] && b[v]->Opened_gen == a[r]->Opened_gen);
}

proof fn lemma_strip_opened(a: Seq<Act>)
    ensures
        packets_opened(a) == packets_opened(strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_opened(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

/// The counts of RFC 9001 §6.6 read none of recovery's acts.
pub proof fn lemma_worn(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED) ==> may_close(h, cfg, m, b, false, AEAD_LIMIT_REACHED),
{
    hide(life_timed);
    let k = PacketKind::OneRtt;
    lemma_folds(h, cfg, l, m, a, b);
    crate::blind::lemma_blind_packets(h, l, m, turn_end(h, a));
    lemma_strip_opened(a);
    lemma_strip_opened(b);
    lemma_strip_gens(a, k);
    lemma_strip_gens(b, k);
    let g = gen_sent(a);
    crate::blind::lemma_blind_sealing(h, a, k, g);
    crate::blind::lemma_blind_sealing(h, b, k, g);
    if hs_complete(h, cfg, m, b) && gen_acked(h, b, g) {
        lemma_gen_acked(h, cfg, m, l, b, a, g);
    }
}

/// The token a connection that had ended still had (`held_to`).
#[verifier::spinoff_prover]
pub proof fn lemma_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>)
    requires
        alike(l, m, a, b),
        held_to(h, a, d),
    ensures
        held_to(h, b, d),
{
    lemma_folds(h, cfg, l, m, a, b);
    let to = choose|to: Addr| #[trigger] is_held_to(h, a, d, to);
    let g = frames_in(h, a);
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !retired_by_end(h, a, seq)
        && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to));
    let (seq, cid) = (g[i].f->NewConnectionId_seq, g[i].f->NewConnectionId_cid);
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to);
    let k = lemma_act_in(a, b, n);
    assert(sent_with(h, b[k], cid, to));
    assert(!retired_by_end(h, b, seq)) by {
        if exists|x: int| 0 <= x < b.len() && (#[trigger] b[x]) is Opened && told_below(h, b.take(x), seq) {
            let x = choose|x: int| 0 <= x < b.len() && (#[trigger] b[x]) is Opened && told_below(h, b.take(x), seq);
            let y = crate::blind_rest::lemma_act(h, cfg, b, a, x);
            assert(a[y] is Opened && told_below(h, a.take(y), seq));
        }
    }
    assert(is_held_to(h, b, d, to));
}

/// What a Stateless Reset needs of the acts before it.
#[verifier::spinoff_prover]
pub proof fn lemma_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        alike(l, m, a, b),
    ensures
        this_turns(h, a, at) ==> this_turns(h, b, at),
        reset_ok(h, a, at) ==> reset_ok(h, b, at),
{
    lemma_folds(h, cfg, l, m, a, b);
    if last_tick(b) is None && this_turns(h, a, at) && b.len() > 0 {
        lemma_strip_len(a);
        lemma_strip_len(b);
        assert(blank(a[0]) == blank(b[0]));
    }
    if !reset_ok(h, a, at) {
        return;
    }
    let d = ev_data(h[at]);
    let to = choose|to: Addr| #[trigger] is_reset_to(h, a, d, to);
    let g = frames_in(h, a);
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a, seq)
        && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to));
    let cid = g[i].f->NewConnectionId_cid;
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to);
    let k = lemma_act_in(a, b, n);
    assert(sent_with(h, b[k], cid, to));
    assert(is_reset_to(h, b, d, to));
}

/// So it is of one by a connection that had ended, for a reason that both lives have.
#[verifier::spinoff_prover]
proof fn lemma_reset_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, x: int, at: int)
    requires
        alike(l, m, a, b),
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        l.acts.len() > 0,
        b.is_prefix_of(m.acts),
        0 <= at < h.len() && h[at] is Recv,
        held_to(h, a, ev_data(h[at])),
        said_from(h, cfg, l, m, a, x),
    ensures
        reset_shut_ok(h, cfg, m, b, at),
{
    lemma_held(h, cfg, l, m, a, b, ev_data(h[at]));
    let k = lemma_reason_carried(h, cfg, l, m, a, b, x);
    assert(shut_from(h, cfg, m, b, k));
}

/// One by a connection whose table only the list with loss recovery's acts shows full: that list has the reason itself.
#[verifier::spinoff_prover]
proof fn lemma_reset_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, n: int, i: int, at: int)
    requires
        same_life(l, m),
        0 <= n < l.acts.len(),
        0 <= i < m.acts.len(),
        l.acts[n] == m.acts[i],
        m.acts[i] is Reset,
        alike(l, m, l.acts.take(n), m.acts.take(i)),
        reset_shut_beside(h, cfg, l, m, l.acts, n, at),
        exists|t: int| #[trigger] done_posn(h, cfg, m, l.acts, n, t),
    ensures
        reset_shut_ok(h, cfg, m, m.acts.take(i), at),
{
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    let d = ev_data(h[at]);
    assert(held_to(h, a, d));
    lemma_held(h, cfg, l, m, a, b, d);
    let t = choose|t: int| #[trigger] done_posn(h, cfg, m, l.acts, n, t);
    assert(strip(m.acts.take(t)) == strip(b)) by {
        assert(strip(a) == strip(b));
    }
    assert(t == i) by {
        if t < i {
            crate::strip::lemma_strip_take(m.acts, t, i);
        } else if i < t {
            crate::strip::lemma_strip_take(m.acts, i, t);
        }
    }
    let x = choose|x: int| #[trigger] done_at(h, cfg, m, b, x);
    assert(full_at(h, cfg, m, b, x));
    assert(may_close(h, cfg, m, b, false, INTERNAL_ERROR));
    assert(b.take(b.len() as int) =~= b);
    assert(close_known(h, cfg, m, b.take(b.len() as int), PacketKind::OneRtt, false, INTERNAL_ERROR));
    assert(shut_from(h, cfg, m, b, b.len() as int));
}

/// `acts_reset` of the whole life, from the plain one's and what it takes from the whole life.
pub proof fn lemma_rest_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        acts_reset_beside(h, cfg, l, m),
    ensures
        acts_reset(h, cfg, m),
{
    reveal(acts_reset);
    reveal(acts_reset_beside);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Reset { at } ==> this_turns(h, m.acts.take(i), at)
        && (reset_ok(h, m.acts.take(i), at) || reset_shut_ok(h, cfg, m, m.acts.take(i), at))) by {
        if let Act::Reset { at } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_reset(h, cfg, l, m, l.acts.take(n), m.acts.take(i), at);
            if reset_shut_beside(h, cfg, l, m, l.acts, n, at) {
                let (a, b) = (l.acts.take(n), m.acts.take(i));
                if exists|x: int| #[trigger] said_from(h, cfg, l, m, a, x) {
                    let x = choose|x: int| #[trigger] said_from(h, cfg, l, m, a, x);
                    assert(held_to(h, a, ev_data(h[at])));
                    assert(b.is_prefix_of(m.acts)) by {
                        assert(m.acts.take(i) =~= b);
                    }
                    lemma_reset_said(h, cfg, l, m, a, b, x, at);
                } else {
                    lemma_reset_done(h, cfg, l, m, n, i, at);
                }
            }
        }
    }
}

/// The packets sent are the same.
pub proof fn lemma_rest_spun(l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_spun(l),
    ensures
        dgrams_spun(m),
{
    reveal(dgrams_spun);
    assert forall|i: int, k: int, j: int, n: int|
        #[trigger] one_rtt_at(m.acts, i, k) && #[trigger] one_rtt_at(m.acts, j, n) && m.acts[i]->Sent_ps[k].dcid == m.acts[j]->Sent_ps[n].dcid implies m.acts[i]->Sent_ps[k].spin
        == m.acts[j]->Sent_ps[n].spin by {
        let x = lemma_at(l, m, i);
        let y = lemma_at(l, m, j);
        assert(one_rtt_at(l.acts, x, k) && one_rtt_at(l.acts, y, n));
    }
}

/// The replies are the same.
pub proof fn lemma_rest_unreplied(l: Life, m: Life)
    requires
        same_life(l, m),
        resets_unreplied(l),
    ensures
        resets_unreplied(m),
{
    reveal(resets_unreplied);
    reveal(unreplied);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> unreplied(m.acts, ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert(strip(m.acts) == strip(l.acts)) by { reveal(same_life) }
            assert forall|x: u64| was_replied(m.acts, x) implies #[trigger] was_replied(l.acts, x) by {
                crate::blind::lemma_blind_replied(m.acts, l.acts, x);
            }
        }
    }
}

/// What is left to send with.
proof fn lemma_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        unspent(h, cfg, l, a),
    ensures
        unspent(h, cfg, m, b),
{
    hide(discarded);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) implies discarded(h, cfg, m, b, k) by {
        lemma_discarded(h, cfg, l, m, a, b, k);
    }
    crate::blind::lemma_blind_sealing(h, a, PacketKind::Initial, 0);
    crate::blind::lemma_blind_sealing(h, b, PacketKind::Initial, 0);
    crate::blind::lemma_blind_sealing(h, a, PacketKind::Handshake, 0);
    crate::blind::lemma_blind_sealing(h, b, PacketKind::Handshake, 0);
}

pub proof fn lemma_rest_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_unspent(h, cfg, l),
    ensures
        dgrams_unspent(h, cfg, m),
{
    hide(unspent);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) is Sent ==> unspent(h, cfg, m, m.acts.take(i))) by {
        if m.acts[i] is Sent {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_unspent(h, cfg, l, m, l.acts.take(n), m.acts.take(i));
        }
    }
}

} // verus!
