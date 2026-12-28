//! The datagrams of a life whose client stayed at one address go there, on the path the connection is on, within its window
//! (`master::sent_allowed`, docs/areas/cl-actok.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::act_ok::stays;
use crate::fits_run::all_fits;
use crate::home::*;
use crate::home_fits::*;
use crate::master::*;
use crate::sent_from::*;
use crate::theorem::*;
use quic::api::recovery::BURST;
use quic::datagram::SpecOutPacket;

verus! {

/// Each datagram fits its window or is a probe, of a client that stays at one address.
#[verifier::opaque]
pub open spec fn windows_fit(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|x: Addr| #[trigger] one_address(h, l, x) ==> all_fits(h, cfg, l, x, l.acts)
}

/// Of the datagram `h[at]`, after the acts `a` of a life that stayed: where it goes, and that it may go now, but for a persistent congestion
/// not counted, and for the window of one that validates a path or brings HANDSHAKE_DONE (`takes_reserve`) at the last time a life that `ran_out` sends.
#[verifier::opaque]
pub open spec fn window_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let to = ev_peer(h[at]);
    stays(h, l) ==> {
        &&& to == current_path(h, cfg, l, a)
        &&& weighs_any(h, at, ps) ==> (none_kept(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd || takes_reserve(ps) && no_later_send(h, l, at) && ran_out(h, l)) && burst(
            h,
            cfg,
            l,
            a,
            false,
        ) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
    }
}

/// A life with loss recovery's acts begins as it does without.
pub proof fn lemma_first_same(l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        l.acts.len() > 0 && m.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        m.acts[0] is Opened || m.acts[0] is Refused,
{
    reveal(crate::strip::same_life);
    crate::strip::lemma_strip_len(l.acts);
    crate::strip::lemma_strip_len(m.acts);
    assert(crate::strip::blank(m.acts[0]) == crate::strip::blank(l.acts[0]));
}

/// A datagram goes to an address that a packet came from.
#[verifier::spinoff_prover]
proof fn lemma_goes_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, x: Addr)
    requires
        one_address(h, l, x),
        dgrams_from(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        ev_peer(h[l.acts[n]->Sent_at as int]) == x,
        n > 0,
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    assert(dgram_from(h, cfg, a, at, ps)) by {
        reveal(dgrams_from);
    }
    reveal(dgram_from);
    let i = choose|i: int| 0 <= i < a.len() && crate::when_came::from_there(h, #[trigger] a[i], ev_peer(h[at]));
    assert(a[i] == l.acts[i]);
}

/// ... and says no stream data again whose acknowledgment recovery took in.
#[verifier::spinoff_prover]
pub proof fn lemma_stay_hushed(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        windows_fit(h, cfg, l),
        stays(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        crate::hushed::hushed(h, l.acts.take(n), l.acts[n]->Sent_ps),
{
    let x = choose|x: Addr| #[trigger] one_address(h, l, x);
    assert(act_fits(h, cfg, l, x, l.acts.take(n), l.acts[n])) by {
        reveal(windows_fit);
        reveal(all_fits);
    }
    reveal(act_fits);
}

#[verifier::spinoff_prover]
pub proof fn lemma_window_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        dgrams_from(h, cfg, l),
        windows_fit(h, cfg, l),
        l.acts[0] is Opened || l.acts[0] is Refused,
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        window_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps),
{
    let a = l.acts.take(n);
    reveal(window_had);
    if stays(h, l) {
        let x = choose|x: Addr| #[trigger] one_address(h, l, x);
        lemma_goes_to(h, cfg, l, n, x);
        assert(homebody(h, a, x)) by {
            reveal(homebody);
            assert forall|i: int| 0 <= i < a.len() implies home_act(h, #[trigger] a[i], x) by {
                assert(a[i] == l.acts[i]);
            }
        }
        assert(a[0] == l.acts[0]);
        lemma_home_path(h, cfg, l, a, x);
        assert(act_fits(h, cfg, l, x, a, l.acts[n])) by {
            reveal(windows_fit);
            reveal(all_fits);
        }
        reveal(act_fits);
    }
}

} // verus!
