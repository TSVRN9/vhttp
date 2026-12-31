//! ACK frames in several packets of the closing datagram, no two of them of one packet number space (RFC 9000 §12.3), as an Initial, a
//! Handshake and a 1-RTT packet that all acknowledge: what `gone_lead::led_last` asks of the acts, and that it says the same of the acts
//! without recovery's.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::gone_lead::{ackless_act, lemma_back, lemma_back_same, lemma_prefix_run};
use crate::gone_took::lemma_idle_rtt;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{ld_ok, LdRun};

verus! {

/// Of the packets `n` to `s` of `a`, no two with ACK frames are of one packet number space.
pub open spec fn acks_apart(a: Seq<Act>, n: int, s: int) -> bool {
    forall|i: int, j: int|
        n <= i < j <= s && !is_rec(#[trigger] a[i]) && !is_rec(#[trigger] a[j]) && !ackless_act(a[i]) && !ackless_act(a[j]) ==> a[i]->Opened_p.kind
            != a[j]->Opened_p.kind
}

/// So of the same packets among the acts `a`, `g`'s with recovery's taken out and put elsewhere.
pub(crate) proof fn lemma_apart_back(a: Seq<Act>, g: Seq<Act>, v: int, u: int, n: int, s: int)
    requires
        strip(a) == strip(g),
        0 <= n < s < g.len() && !is_rec(g[n]) && !is_rec(g[s]),
        0 <= v < u < a.len() && !is_rec(a[v]) && !is_rec(a[u]),
        strip(a.take(v)) == strip(g.take(n)),
        strip(a.take(u)) == strip(g.take(s)),
        acks_apart(g, n, s),
        forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) ==> a[t] is Opened,
    ensures
        acks_apart(a, v, u),
{
    assert forall|i: int, j: int|
        v <= i < j <= u && !is_rec(#[trigger] a[i]) && !is_rec(#[trigger] a[j]) && !ackless_act(a[i]) && !ackless_act(a[j]) implies a[i]->Opened_p.kind
        != a[j]->Opened_p.kind by {
        assert(a[i] is Opened && a[j] is Opened);
        let ki = lemma_back(a, g, v, n, i);
        if i == v {
            lemma_back_same(g, ki, n, a, i);
        }
        let kj = lemma_back(a, g, i, ki, j);
        let k2 = lemma_back(a, g, u, s, j);
        lemma_back_same(g, k2, kj, a, j);
        if j == u {
            lemma_back_same(g, kj, s, a, j);
        }
        assert(n <= ki < kj <= s);
        assert(blank(g[ki]) == blank(a[i]) && blank(g[kj]) == blank(a[j]));
        assert(g[ki] is Opened && g[kj] is Opened && g[ki]->Opened_p == a[i]->Opened_p && g[kj]->Opened_p == a[j]->Opened_p);
        assert(!ackless_act(g[ki]) && !ackless_act(g[kj]));
    }
}

/// So of the unit's acts `ys`, which are `a`'s from `len` on.
pub(crate) proof fn lemma_apart_shift(a: Seq<Act>, ys: Seq<Act>, len: int, u: int)
    requires
        0 <= len <= u < a.len(),
        u - len < ys.len(),
        acks_apart(a, len, u),
        forall|i: int| 0 <= i <= u - len ==> #[trigger] ys[i] == a[len + i],
    ensures
        acks_apart(ys, 0, u - len),
{
    assert forall|i: int, j: int|
        0 <= i < j <= u - len && !is_rec(#[trigger] ys[i]) && !is_rec(#[trigger] ys[j]) && !ackless_act(ys[i]) && !ackless_act(ys[j]) implies ys[
        i]->Opened_p.kind != ys[j]->Opened_p.kind by {
        assert(ys[i] == a[len + i] && ys[j] == a[len + j]);
    }
}

/// A history that another goes on from by no frame: the same round trip.
pub(crate) proof fn lemma_idle_same(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        ld_ok(n),
        homed(n, 0),
    ensures
        o.now_state().v.rtt[0] == n.now_state().v.rtt[0],
{
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    assert(o.now_state() == n.at(i) && 0 <= i <= j && forall|v: int| i <= v < j ==> no_frames((#[trigger] n.steps[v]).act)) by {
        reveal(ld_idle);
        lemma_prefix_run(o, n);
    }
    lemma_idle_rtt(n, i, j);
    assert(n.at(j) == n.now_state());
}

} // verus!
