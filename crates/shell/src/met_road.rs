//! `master::path_failed` of an address across acts that go on: the steps of the road's half of `chal_run::sends_settled`.
//! A packet the connection follows clears the address it came from; and while the server's clock stands, the address does not
//! fail unless a new send's wait is over already. So a path the connection moves back to, marked or not yet validated, is one
//! a packet came from after every wait.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::counted::lemma_taken_grows;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
use quic::frame::SpecFrame;

verus! {

/// The packet the last act opened, one the connection follows, came from `x`: every wait that is over has an answer to it.
pub proof fn lemma_followed_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        a.last() matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames),
    ensures
        !path_failed(h, cfg, l, a, x),
{
    if path_failed(h, cfg, l, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
            &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM
        };
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        let last = a.len() - 1;
        assert(n != last);
        assert(a.take(last + 1) =~= a);
        assert(!ask_met(h, a, last, x, true));
        assert(came_from(h, a, last, x, t as int));
    }
}

/// What the path had carried, the longer acts have it carry.
pub(crate) proof fn lemma_carried_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        carried_full(h, a, x),
    ensures
        carried_full(h, b, x),
{
    reveal(answered_in);
    assert(crate::amps::no_drop(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
            assert(a[i] == b[i]);
        }
    }
    crate::amps::lemma_since_all(h, a, x);
    crate::amps::lemma_since_all(h, b, x);
    if answered_in(h, a, x, true) {
        let (i, d) = choose|i: int, d: Seq<u8>| 0 <= i < a.len() && #[trigger] answered_by(a[i], d) && answer_counts(h, a.take(i), x, d, true);
        assert(b[i] == a[i]);
        assert(b.take(i) =~= a.take(i));
        assert(answered_by(b[i], d));
        assert(answered_in(h, b, x, true));
    } else {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
            && ev_peer(h[at]) == x);
        assert(b[i] == a[i]);
    }
}

/// An address that has not failed does not fail by acts at the same clock, where each new send to it waits past that clock.
pub proof fn lemma_unfailed_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        time_of(h, b) == time_of(h, a),
        !path_failed(h, cfg, l, a, x),
        forall|n: int| a.len() <= n < b.len() && #[trigger] ask_met(h, b, n, x, false)
            ==> waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x) > time_of(h, b),
    ensures
        !path_failed(h, cfg, l, b, x),
{
    if path_failed(h, cfg, l, b, x) {
        let n = choose|n: int| 0 <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|i: int| n < i < b.len() ==> !#[trigger] ask_met(h, b, i, x, true) && !came_from(h, b, i, x, t)
            &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM
        };
        assert(n < a.len());
        assert(b[n] == a[n]);
        assert(b.take(n) =~= a.take(n));
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        assert(ask_met(h, a, n, x, false)) by {
            let ps = a[n]->Sent_ps;
            let i = choose|i: int| 0 <= i < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d)
                && taken_for(h, b, n, x, d) == false);
            let d = frames_of(0, x, ps)[i].f->PathChallenge_0;
            if taken_for(h, a, n, x, d) {
                lemma_taken_grows(h, a, b, n, x, d);
            }
        }
        assert forall|i: int| n < i < a.len() implies !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
            assert(b[i] == a[i]);
            assert(b.take(i + 1) =~= a.take(i + 1));
            assert(!ask_met(h, b, i, x, true) && !came_from(h, b, i, x, t));
            if ask_met(h, a, i, x, true) {
                let ps = a[i]->Sent_ps;
                let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
                    && taken_for(h, a, i, x, d) == true);
                let d = frames_of(0, x, ps)[k].f->PathChallenge_0;
                lemma_taken_grows(h, a, b, i, x, d);
                assert(ask_met(h, b, i, x, true));
            }
        }
        if validated(h, a, x) {
            crate::paths_valid::lemma_validated_more(h, a, b, x);
        }
        if carried_full(h, a, x) {
            lemma_carried_more(h, a, b, x);
        }
    }
}

} // verus!
