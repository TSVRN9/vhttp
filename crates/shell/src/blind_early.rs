//! More of `master::accounts_proved` that reads nothing of loss recovery's acts (blind_rest.rs): why a packet was refused with KEY_UPDATE_ERROR
//! (`update_early`, `keys_crossed`), what a client's Stateless Reset needs (`client_reset::acts_reset`), and that no datagram goes once a key or
//! the packet numbers are spent (`spent::dgrams_unspent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
#[cfg(verus_keep_ghost)]
use crate::client_reset::acts_reset;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::spent::{dgrams_unspent, late_ack, size_left, space_done, unspent};
use quic::datagram::SpecOutPacket;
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
        reset_ok(h, a, at),
    ensures
        reset_ok(h, b, at),
{
    lemma_folds(h, cfg, l, m, a, b);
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

/// Nor does the turn.
proof fn lemma_turns(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        alike(l, m, a, b),
        this_turns(h, a, at),
    ensures
        this_turns(h, b, at),
{
    lemma_folds(h, cfg, l, m, a, b);
    if last_tick(b) is None && this_turns(h, a, at) && b.len() > 0 {
        lemma_strip_len(a);
        lemma_strip_len(b);
        assert(blank(a[0]) == blank(b[0]));
    }
}

/// One that had closed: where, and why.
#[verifier::spinoff_prover]
proof fn lemma_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, e: int, n: int) -> (k: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        0 <= e <= l.acts.len() && 0 <= i <= m.acts.len(),
        alike(l, m, l.acts.take(e), m.acts.take(i)),
        0 <= n <= e,
        closed_so(h, cfg, l, n),
    ensures
        0 <= k <= i,
        closed_so(h, cfg, m, k),
{
    reveal(closed_so);
    let (a, b) = (l.acts.take(e), m.acts.take(i));
    let k = crate::blind_rest::lemma_cut(a, b, n);
    assert(a.take(n) =~= l.acts.take(n) && b.take(k) =~= m.acts.take(k));
    crate::tokens_here::lemma_blind_since(l, m, n, k);
    let (s, app, c) = choose|s: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, l.acts.take(n), s, app, c);
    crate::blind_gone::lemma_starts_take(a, n);
    crate::blind_gone::lemma_starts_take(b, k);
    crate::blind_rest::lemma_known(h, cfg, l, m, a.take(n), b.take(k), s, app, c);
    k
}

#[verifier::spinoff_prover]
proof fn lemma_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, e: int, i: int, at: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        0 <= e <= l.acts.len() && 0 <= i <= m.acts.len(),
        alike(l, m, l.acts.take(e), m.acts.take(i)),
        this_turns(h, l.acts.take(e), at),
        reset_let(h, cfg, l, l.acts.take(e), at),
    ensures
        this_turns(h, m.acts.take(i), at),
        reset_let(h, cfg, m, m.acts.take(i), at),
{
    let (a, b) = (l.acts.take(e), m.acts.take(i));
    lemma_turns(h, cfg, l, m, a, b, at);
    if reset_ok(h, a, at) {
        lemma_reset(h, cfg, l, m, a, b, at);
    } else {
        lemma_held(h, cfg, l, m, a, b, ev_data(h[at]));
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] closed_so(h, cfg, l, n);
        let k = lemma_closed(h, cfg, l, m, i, e, n);
        assert(closed_so(h, cfg, m, k));
    }
}

pub proof fn lemma_rest_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        acts_reset(h, cfg, l),
    ensures
        acts_reset(h, cfg, m),
{
    reveal(acts_reset);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Reset { at } ==> this_turns(h, m.acts.take(i), at)
        && reset_let(h, cfg, m, m.acts.take(i), at)) by {
        if let Act::Reset { at } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_let(h, cfg, l, m, n, i, at);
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

proof fn lemma_sized(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        alike(l, m, a, b),
        size_left(h, cfg, l, a, ps),
    ensures
        size_left(h, cfg, m, b, ps),
{
    hide(discarded);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind(h, a);
    lemma_blind(h, b);
    reveal(size_left);
    assert forall|k: PacketKind| #[trigger] past_four_bytes(h, b, k) implies space_done(h, cfg, m, b, k) || late_ack(h, b, ps, k) by {
        assert(past_four_bytes(h, a, k));
        if discarded(h, cfg, l, a, k) {
            lemma_discarded(h, cfg, l, m, a, b, k);
        }
    }
}

pub proof fn lemma_rest_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_unspent(h, cfg, l),
    ensures
        dgrams_unspent(h, cfg, m),
{
    hide(unspent);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> unspent(h, cfg, m, m.acts.take(i))
        && size_left(h, cfg, m, m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_unspent(h, cfg, l, m, l.acts.take(n), m.acts.take(i));
            lemma_sized(h, cfg, l, m, l.acts.take(n), m.acts.take(i), ps);
        }
    }
}

} // verus!
