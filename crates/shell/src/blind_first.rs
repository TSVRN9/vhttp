//! `master::closes_first` reads nothing of loss recovery's acts: the frame a close is for has its place in the whole life too, and no other act
//! had to end the connection there that did not in the life without them. Nor do what a client's reset is (`client_reset::acts_reset`) and that
//! no datagram goes from a spent connection (`spent::dgrams_unspent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::client_reset::acts_reset;
use crate::master::*;
use crate::spent::{dgrams_unspent, space_done, unspent};
use crate::strip::*;
use crate::theorem::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// Act `n` of `a`, a packet opened, in `b`.
#[verifier::spinoff_prover]
proof fn lemma_spot(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int) -> (k: int)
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

/// If act `k` of `b` had to end the connection, so had an act of `a`, at the same place.
#[verifier::spinoff_prover]
proof fn lemma_ends_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: int) -> (n: int)
    requires
        alike(l, m, a, b),
        act_ends(h, cfg, b, k),
    ensures
        act_ends(h, cfg, a, n),
        strip(a.take(n)) == strip(b.take(k)),
{
    hide(frame_ends);
    let n = lemma_spot(h, b, a, k);
    lemma_folds(h, cfg, l, m, a, b);
    n
}

#[verifier::spinoff_prover]
proof fn lemma_closed_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int, i: int, c: u64)
    requires
        alike(l, m, a, b),
        frame_closed(h, cfg, l, a, n, i, c),
    ensures
        exists|k: int| #[trigger] frame_closed(h, cfg, m, b, k, i, c),
{
    hide(act_ends);
    let k = lemma_spot(h, a, b, n);
    lemma_folds(h, cfg, l, m, a, b);
    assert forall|x: int| x != k implies !#[trigger] act_ends(h, cfg, b, x) by {
        if act_ends(h, cfg, b, x) {
            let y = lemma_ends_at(h, cfg, l, m, a, b, x);
            assert(y == n);
            assert(0 <= x < b.len() && b[x] is Opened) by {
                reveal(act_ends);
            }
            if x < k {
                lemma_strip_take(b, x, k);
            } else {
                lemma_strip_take(b, k, x);
            }
        }
    }
    assert(frame_closed(h, cfg, m, b, k, i, c));
}

#[verifier::spinoff_prover]
proof fn lemma_first_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        first_ended(h, cfg, l, a, app, c),
        refused_first(a, app, c),
    ensures
        first_ended(h, cfg, m, b, app, c),
        refused_first(b, app, c),
{
    hide(act_ends);
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Refused { code, .. } ==> !app && code == c) by {
        if b[i] is Refused {
            let n = lemma_act_in(b, a, i);
            assert(a[n] is Refused);
        }
    }
    if forall|n: int| !#[trigger] act_ends(h, cfg, a, n) {
        assert forall|n: int| !#[trigger] act_ends(h, cfg, b, n) by {
            if act_ends(h, cfg, b, n) {
                let y = lemma_ends_at(h, cfg, l, m, a, b, n);
            }
        }
    } else {
        let (n, i) = choose|n: int, i: int| #[trigger] frame_closed(h, cfg, l, a, n, i, c);
        lemma_closed_for(h, cfg, l, m, a, b, n, i, c);
    }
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
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_first(h, cfg, l, a, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                SpecFrame::ConnectionClose { app, error_code, .. } ==> first_ended(h, cfg, m, b, app, error_code) && refused_first(b, app, error_code)) by {
                if let SpecFrame::ConnectionClose { app, error_code, .. } = ps[j].frames[x] {
                    lemma_first_same(h, cfg, l, m, a, b, app, error_code);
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
