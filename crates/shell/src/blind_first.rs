//! blind_rest.rs for three more conjuncts of `master::accounts_proved`: that no close passes over what had to end the connection
//! (`closes_first`), what a client's reset is (`client_reset::acts_reset`), and that no datagram goes from a spent connection
//! (`spent::dgrams_unspent`).
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::client_reset::acts_reset;
use crate::master::*;
use crate::spent::{dgrams_unspent, space_done, unspent};
use crate::strip::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// An act of a connection's own makes `strip` longer.
proof fn lemma_longer(b: Seq<Act>, y: int, k: int)
    requires
        0 <= y < k <= b.len(),
        !is_rec(b[y]),
    ensures
        strip(b.take(y)).len() < strip(b.take(k)).len(),
    decreases k,
{
    assert(b.take(k).drop_last() =~= b.take(k - 1) && b.take(k).last() == b[k - 1]);
    if y < k - 1 {
        lemma_longer(b, y, k - 1);
    }
}

/// The packet that act `n` of `a` opened, at its place in `b`.
#[verifier::spinoff_prover]
proof fn lemma_opened_at(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int) -> (k: int)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        0 <= n < a.len(),
        a[n] is Opened,
    ensures
        0 <= k < b.len() && b[k] is Opened && b[k]->Opened_p == a[n]->Opened_p,
        strip(b.take(k)) == strip(a.take(n)),
        frames_in(h, b.take(k)) == frames_in(h, a.take(n)),
        frames_in(h, b.take(k + 1)) == frames_in(h, a.take(n + 1)),
        frames_out(h, b.take(k)) == frames_out(h, a.take(n)),
{
    let k = lemma_place(b, a, n);
    lemma_blind(h, a.take(n));
    lemma_blind(h, b.take(k));
    assert(a.take(n + 1).drop_last() =~= a.take(n) && a.take(n + 1).last() == a[n]);
    assert(b.take(k + 1).drop_last() =~= b.take(k) && b.take(k + 1).last() == b[k]);
    assert(strip(a.take(n + 1)) == strip(b.take(k + 1)));
    lemma_blind(h, a.take(n + 1));
    lemma_blind(h, b.take(k + 1));
    k
}

/// The frame that the one closed for, the other closed for.
#[verifier::spinoff_prover]
proof fn lemma_frame_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int, i: int, c: u64) -> (k: int)
    requires
        alike(l, m, a, b),
        frame_closed(h, cfg, l, a, n, i, c),
    ensures
        frame_closed(h, cfg, m, b, k, i, c),
        frames_in(h, b.take(k + 1)) == frames_in(h, a.take(n + 1)),
{
    hide(frame_why);
    hide(frame_ends);
    lemma_folds(h, cfg, l, m, a, b);
    let k = lemma_opened_at(h, a, b, n);
    assert forall|y: int| y != k implies !#[trigger] act_ends(h, cfg, b, y) by {
        if act_ends(h, cfg, b, y) {
            let z = lemma_opened_at(h, b, a, y);
            assert(act_ends(h, cfg, a, z));
            assert(z == n);
            if y < k {
                lemma_longer(b, y, k);
            } else {
                lemma_longer(b, k, y);
            }
        }
    }
    k
}

#[verifier::spinoff_prover]
proof fn lemma_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        first_ended(h, cfg, l, a, app, c),
        refused_first(a, app, c),
    ensures
        first_ended(h, cfg, m, b, app, c),
        refused_first(b, app, c),
{
    hide(act_ends);
    hide(frame_closed);
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Refused { code, .. } ==> !app && code == c) by {
        if b[i] is Refused {
            let n = lemma_act_in(b, a, i);
            assert(a[n] is Refused);
        }
    }
    if forall|n: int| !#[trigger] act_ends(h, cfg, a, n) {
        assert forall|n: int| !#[trigger] act_ends(h, cfg, b, n) by {
            if act_ends(h, cfg, b, n) {
                lemma_turn(l, m, a, b);
                lemma_act_ends(h, cfg, m, l, b, a, n);
            }
        }
    } else {
        let (n, i) = choose|n: int, i: int| #[trigger] frame_closed(h, cfg, l, a, n, i, c);
        let k = lemma_frame_closed(h, cfg, l, m, a, b, n, i, c);
        assert(frame_closed(h, cfg, m, b, k, i, c));
    }
}

/// What broke the rule before the client's close in the one, did in the other.
#[verifier::spinoff_prover]
pub proof fn lemma_broke(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, c: u64)
    requires
        alike(l, m, a, b),
        broke_first(h, cfg, l, a, c),
    ensures
        broke_first(h, cfg, m, b, c),
{
    hide(frame_closed);
    lemma_folds(h, cfg, l, m, a, b);
    let (n, i) = choose|n: int, i: int| #[trigger] before_theirs(h, cfg, l, a, n, i, c);
    let k = lemma_frame_closed(h, cfg, l, m, a, b, n, i, c);
    assert(before_theirs(h, cfg, m, b, k, i, c));
}

#[verifier::spinoff_prover]
pub proof fn lemma_rest_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        closes_first(h, cfg, l),
    ensures
        closes_first(h, cfg, m),
{
    hide(first_ended);
    hide(refused_first);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_first(
        h, cfg, m, m.acts.take(i), ps)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_first(h, cfg, l, a, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                SpecFrame::ConnectionClose { app, error_code, .. } ==> first_ended(h, cfg, m, b, app, error_code) && refused_first(b, app, error_code)) by {
                if let SpecFrame::ConnectionClose { app, error_code, .. } = ps[j].frames[x] {
                    lemma_first(h, cfg, l, m, a, b, app, error_code);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        alike(l, m, a, b),
        reset_ok(h, a, at),
    ensures
        this_turns(h, a, at) ==> this_turns(h, b, at),
        reset_ok(h, b, at),
{
    lemma_folds(h, cfg, l, m, a, b);
    if last_tick(a) is None && this_turns(h, a, at) {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: x, .. } ==> x == at) && (b[i] matches
            Act::Refused { at: x, .. } ==> x == at) by {
            if b[i] is Opened || b[i] is Refused {
                let n = lemma_act_in(b, a, i);
                assert(a[n] is Opened || a[n] is Refused);
            }
        }
    }
    let d = ev_data(h[at]);
    let to = choose|to: Addr| #[trigger] is_reset_to(h, a, d, to);
    let i = choose|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches
        SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a, seq)
        && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to));
    let cid = frames_in(h, a)[i].f->NewConnectionId_cid;
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to);
    let k = lemma_act_in(a, b, n);
    assert(sent_with(h, b[k], cid, to));
    assert(frames_in(h, b)[i] == frames_in(h, a)[i]);
    assert(is_reset_to(h, b, d, to));
}

#[verifier::spinoff_prover]
pub proof fn lemma_rest_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        acts_reset(h, l),
    ensures
        acts_reset(h, m),
{
    hide(reset_ok);
    hide(this_turns);
    reveal(acts_reset);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Reset { at } ==> this_turns(
        h, m.acts.take(i), at) && reset_ok(h, m.acts.take(i), at)) by {
        if let Act::Reset { at } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_reset(h, cfg, l, m, l.acts.take(n), m.acts.take(i), at);
        }
    }
}

proof fn lemma_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        space_done(h, cfg, l, a, k),
    ensures
        space_done(h, cfg, m, b, k),
{
    lemma_folds(h, cfg, l, m, a, b);
    if discarded(h, cfg, l, a, k) {
        lemma_discarded(h, cfg, l, m, a, b, k);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_rest_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_unspent(h, cfg, l),
    ensures
        dgrams_unspent(h, cfg, m),
{
    hide(space_done);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) is Sent ==> unspent(h, cfg, m, m.acts.take(i))) by {
        if m.acts[i] is Sent {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] is Sent);
            assert(unspent(h, cfg, l, a));
            assert forall|k: PacketKind| sealed(a, k, 0) == sealed(b, k, 0) && pkts(h, a) == pkts(h, b) by {
                lemma_blind_sealing(h, a, k, 0);
                lemma_blind_sealing(h, b, k, 0);
            }
            if space_done(h, cfg, l, a, PacketKind::Initial) {
                lemma_done(h, cfg, l, m, a, b, PacketKind::Initial);
            }
            if space_done(h, cfg, l, a, PacketKind::Handshake) {
                lemma_done(h, cfg, l, m, a, b, PacketKind::Handshake);
            }
        }
    }
}

} // verus!
