//! Where a connection goes when the validation of the path it is on fails: to the address validated last, of those that carry a QUIC packet
//! (`master::path_back`; RFC 9000 §9.3.2; carryover mm-path-act). `proved_unit` says what the acts and the connection's paths are to each
//! other after the timer's unit; this file reads it at the act that gave up the wait.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{asked_to, lemma_since_all, no_drop};
use crate::asked_from::lemma_asks_frame;
use crate::lives::*;
use crate::master::*;
use crate::proved::*;
use crate::proved_fed::{all_held, lemma_as_path};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::waited::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, tr};
use quic::api_spec::path_run::*;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::path::usable;
use quic::path::PathState;

verus! {

// =====================================================================================================================
// The acts up to the one that gave up the wait
// =====================================================================================================================

/// None of the acts from the `n`th on opened a packet, sent one, or gave up a wait or a path.
pub open spec fn mere(g: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < g.len() ==> !((#[trigger] g[i]) is Opened) && !(g[i] is Lapsed) && !(g[i] is Dropped) && !(g[i] is Sent)
}

/// `g` begins with `c`, and goes on with such acts alone.
#[verifier::opaque]
pub open spec fn so_far(g: Seq<Act>, c: Seq<Act>) -> bool {
    c.is_prefix_of(g) && mere(g, c.len() as int) && no_drop(g) && c.len() > 0
}

/// `c` is `g` up to the act that gave up a wait.
pub open spec fn up_to(g: Seq<Act>, c: Seq<Act>) -> bool {
    so_far(g, c) && c.last() is Lapsed
}

/// Who was proved to be there was so by then.
proof fn lemma_proven_by(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, n: int, x: Addr)
    requires
        so_far(g, c),
        proves_at(h, g, n, x),
    ensures
        proves_at(h, c, n, x),
{
    reveal(so_far);
    assert(g[n] is Opened);
    lemma_proves_grows(h, c, g, n, x);
}

/// What had to be taken for a proof still has to.
#[verifier::spinoff_prover]
proof fn lemma_sure_on(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, n: int, x: Addr)
    requires
        up_to(g, c),
        proves_sure(h, c, n, x),
    ensures
        proves_sure(h, g, n, x),
        c[n]->Opened_p.kind is Handshake && ev_peer(h[c[n]->Opened_at]) == x || (exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x) && full_dgram(h, c[i]))
            ==> carried_sure(h, g, x),
{
    hide(sure_out);
    reveal(so_far);
    assert(c[c.len() - 1] is Lapsed && c[n] is Opened);
    lemma_cut(c, g, n);
    lemma_cut(c, g, n + 1);
    assert(c.take(n + 2) =~= g.take(n + 2)) by {
        lemma_cut(c, g, n + 2);
    }
    assert forall|m: int| n < m < g.len() implies #[trigger] g[m] != (Act::Dropped { to: x }) by {
        assert(!(g[m] is Dropped));
    }
    assert forall|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x) implies sure_answer(h, g, n, i, d, x) && g[i] == c[i] by {
        assert(0 <= i < n) by {
            reveal(sure_out);
        }
        lemma_cut(c, g, i);
    }
    let hs = c[n]->Opened_p.kind is Handshake && ev_peer(h[c[n]->Opened_at]) == x;
    if !hs {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x);
        assert(sure_answer(h, g, n, i, d, x));
    }
    if !hs && exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x) && full_dgram(h, c[i]) {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x) && full_dgram(h, c[i]);
        assert(sure_answer(h, g, n, i, d, x) && full_dgram(h, g[i]));
        assert(proves_sure(h, g, n, x));
        assert(carried_sure(h, g, x));
    }
    if hs {
        assert(proves_sure(h, g, n, x) && g[n]->Opened_p.kind is Handshake);
        assert(carried_sure(h, g, x));
    }
}

/// The frames that came are the same.
pub proof fn lemma_mere_in(h: Seq<Ev>, g: Seq<Act>, n: int)
    requires
        0 <= n <= g.len(),
        mere(g, n),
    ensures
        frames_in(h, g) == frames_in(h, g.take(n)),
    decreases g.len(),
{
    if n == g.len() {
        assert(g.take(n) =~= g);
    } else {
        let d = g.drop_last();
        assert(!(g[g.len() - 1] is Opened));
        assert(d.take(n) =~= g.take(n));
        assert forall|i: int| n <= i < d.len() implies !((#[trigger] d[i]) is Opened) && !(d[i] is Lapsed) && !(d[i] is Dropped) && !(d[i] is Sent) by {
            assert(d[i] == g[i]);
        }
        lemma_mere_in(h, d, n);
        assert(frames_in(h, d) + Seq::<Fr>::empty() =~= frames_in(h, d));
    }
}

/// So is what was seen of a path's size.
#[verifier::spinoff_prover]
proof fn lemma_carried_by(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, x: Addr)
    requires
        up_to(g, c),
        carried_full(h, g, x),
    ensures
        carried_full(h, c, x),
{
    reveal(so_far);
    assert(g.take(c.len() as int) == c);
    lemma_mere_in(h, g, c.len() as int);
    if exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        assert(i < c.len());
        lemma_cut(c, g, i);
        assert(c[i] == g[i]);
    } else {
        let i = choose|i: int| 0 <= i < g.len() && #[trigger] challenged(h, g, i, x, true) && ev_data(h[g[i]->Sent_at]).len() >= 1200
            && forall|m: int| i < m < g.len() ==> #[trigger] g[m] != (Act::Dropped { to: x });
        assert(g[i] is Sent);
        assert(i < c.len());
        lemma_cut(c, g, i);
        assert(challenged(h, c, i, x, true));
        assert forall|m: int| i < m < c.len() implies #[trigger] c[m] != (Act::Dropped { to: x }) by {
            lemma_cut(c, g, m);
            assert(!(g[m] is Dropped));
        }
    }
}

/// An address it had to find too small then, it has to still.
#[verifier::spinoff_prover]
proof fn lemma_small_on(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, x: Addr)
    requires
        up_to(g, c),
        small_sure(h, c, x),
    ensures
        small_sure(h, g, x),
{
    let n = choose|n: int| #[trigger] small_sure_at(h, c, n, x);
    assert(c.is_prefix_of(g)) by {
        reveal(so_far);
    }
    lemma_cut(c, g, n);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_out(h, c.take(n), i, d, x) && full_dgram(h, c[i]);
    assert(c.take(n)[i] == c[i]);
    lemma_cut(c, g, i);
    assert(sure_out(h, g.take(n), i, d, x) && full_dgram(h, g[i]));
    if carried_full(h, g, x) {
        lemma_carried_by(h, g, c, x);
    }
    assert forall|m: int| n < m implies !#[trigger] proves_at(h, g, m, x) by {
        if proves_at(h, g, m, x) {
            lemma_proven_by(h, g, c, m, x);
        }
    }
    assert(small_sure_at(h, g, n, x));
}

/// One found too small was so by then.
pub proof fn lemma_small_by(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, n: int, x: Addr)
    requires
        so_far(g, c),
        small_at(h, g, n, x),
    ensures
        small_at(h, c, n, x),
{
    reveal(so_far);
    assert(g[n] is Lapsed);
    assert(n < c.len());
    lemma_cut(c, g, n);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] out_at(h, g.take(n), i, d, x) && ev_data(h[g[i]->Sent_at]).len() >= 1200;
    assert(g.take(n)[i] == g[i]);
    lemma_cut(c, g, i);
}

/// Where no path was forgotten, who was proved to be there is `validated`.
#[verifier::spinoff_prover]
pub proof fn lemma_proven_valid(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    requires
        no_drop(a),
        proven(h, a, x),
    ensures
        validated(h, a, x),
{
    let n = choose|n: int| #[trigger] proves_at(h, a, n, x);
    if a[n]->Opened_p.kind is Handshake && ev_peer(h[a[n]->Opened_at]) == x {
        assert(a[n] is Opened);
    } else {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] out_at(h, a.take(n), i, d, x) && a[n]->Opened_p.frames.contains(SpecFrame::PathResponse(d));
        assert(a.take(n)[i] == a[i]);
        assert(asks_at(h, a, i, d, x));
        lemma_asks_frame(h, a, i, d, x);
        lemma_answer_in(h, a, n, d);
        let v = crate::client_reset::lemma_times_in(frames_in(h, a), SpecFrame::PathResponse(d));
        let u = choose|u: int| 0 <= u < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[u]).peer == x && frames_out(h, a)[u].f == SpecFrame::PathChallenge(d);
        lemma_since_all(a, x);
        assert(frames_in(h, a)[v].f == SpecFrame::PathResponse(d));
        assert(answered_in(h, a, x));
    }
}

// =====================================================================================================================
// The paths
// =====================================================================================================================

/// The connection `k`, its paths at the addresses `m`, after the acts `g` of a timer's unit, which gave up waits with the last act of `c`.
#[verifier::opaque]
pub open spec fn over_with(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>) -> bool {
    &&& conn_proved(h, k, m, g)
    &&& trs_lawful(k) && all_held(k, m) && addrs_apart(m)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> k.paths.paths.has(p)
    &&& up_to(g, c)
}

/// A path that has carried 1200 bytes was not found too small.
pub proof fn lemma_ok_unfailed(t: Seq<AmpEv>)
    ensures
        val_run(t).mtu_ok ==> !val_run(t).mtu_failed,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_ok_unfailed(t.drop_last());
    }
}

/// Of the path at `x`, what the connection knows.
#[verifier::spinoff_prover]
proof fn lemma_path_of(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>, p: PathId)
    requires
        over_with(h, k, m, g, c),
        m.contains_key(p),
    ensures
        k.paths.paths.has(p),
        usable(k.paths.paths.path(p)) == (val(k, p).state is Validated && !val(k, p).mtu_failed),
        val(k, p).mtu_ok ==> !val(k, p).mtu_failed,
        val(k, p).state is Validated ==> proven(h, c, m[p]),
        val(k, p).mtu_failed ==> exists|n: int| #[trigger] small_at(h, c, n, m[p]),
        forall|q: PathId| #[trigger] on_addr(m, q, m[p]) ==> q == p,
        up_to(g, c),
{
    hide(proven);
    hide(small_at);
    reveal(over_with);
    lemma_as_path(k, p, arbitrary());
    lemma_ok_unfailed(tr(k.paths.paths, p));
    if val(k, p).state is Validated {
        assert(proven(h, g, m[p])) by {
            reveal(valid_told);
        }
        lemma_proven_all(h, g, c, m[p]);
    }
    if val(k, p).mtu_failed {
        assert(exists|n: int| #[trigger] small_at(h, g, n, m[p])) by {
            reveal(small_told);
        }
        let n = choose|n: int| #[trigger] small_at(h, g, n, m[p]);
        lemma_small_by(h, g, c, n, m[p]);
    }
}

pub proof fn lemma_proven_all(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, x: Addr)
    requires
        so_far(g, c),
        proven(h, g, x),
    ensures
        proven(h, c, x),
{
    let n = choose|n: int| #[trigger] proves_at(h, g, n, x);
    lemma_proven_by(h, g, c, n, x);
}

/// A path the connection can use is one the acts allow it to.
#[verifier::spinoff_prover]
pub proof fn lemma_can_use(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>, p: PathId)
    requires
        over_with(h, k, m, g, c),
        m.contains_key(p),
        usable(k.paths.paths.path(p)),
    ensures
        usable_at(h, c, m[p]),
{
    hide(small_sure);
    hide(proven);
    lemma_path_of(h, k, m, g, c, p);
    if small_sure(h, c, m[p]) {
        lemma_small_on(h, g, c, m[p]);
        assert(exists|q: PathId| #[trigger] on_addr(m, q, m[p]) && val(k, q).mtu_failed) by {
            reveal(over_with);
            reveal(small_known);
        }
    }
}

/// One that it has to use, it can.
#[verifier::spinoff_prover]
pub proof fn lemma_must_use(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>, x: Addr) -> (p: PathId)
    requires
        over_with(h, k, m, g, c),
        usable_sure(h, c, x),
    ensures
        on_addr(m, p, x),
        usable(k.paths.paths.path(p)),
{
    hide(proves_sure);
    hide(small_at);
    hide(proven);
    let n = choose|n: int| #[trigger] proves_sure(h, c, n, x);
    assert(up_to(g, c)) by {
        reveal(over_with);
    }
    lemma_sure_on(h, g, c, n, x);
    assert(proven_sure(h, g, x));
    assert(exists|p: PathId| #[trigger] on_addr(m, p, x) && val(k, p).state is Validated) by {
        reveal(over_with);
        reveal(sure_proved);
    }
    let p = choose|p: PathId| #[trigger] on_addr(m, p, x) && val(k, p).state is Validated;
    lemma_path_of(h, k, m, g, c, p);
    if val(k, p).mtu_failed {
        assert(no_drop(c)) by {
            reveal(so_far);
            assert forall|i: int| 0 <= i < c.len() implies !((#[trigger] c[i]) is Dropped) by {
                lemma_cut(c, g, i);
                assert(!(g[i] is Dropped));
            }
        }
        lemma_proven_valid(h, c, x);
        if carried_sure(h, c, x) {
            lemma_carried_on(h, g, c, x);
            assert(exists|q: PathId| #[trigger] on_addr(m, q, x) && val(k, q).mtu_ok) by {
                reveal(over_with);
                reveal(sure_full);
            }
        }
        assert(too_small(h, c, x));
    }
    p
}

proof fn lemma_carried_on(h: Seq<Ev>, g: Seq<Act>, c: Seq<Act>, x: Addr)
    requires
        up_to(g, c),
        carried_sure(h, c, x),
    ensures
        carried_sure(h, g, x),
{
    let n = choose|n: int| #[trigger] proves_sure(h, c, n, x) && (c[n]->Opened_p.kind is Handshake && ev_peer(h[c[n]->Opened_at]) == x
        || exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, n, i, d, x) && full_dgram(h, c[i]));
    lemma_sure_on(h, g, c, n, x);
}

/// The last act that proved `x`.
proof fn lemma_last_proof(h: Seq<Ev>, a: Seq<Act>, x: Addr, k: int) -> (n: int)
    requires
        0 <= k <= a.len(),
        exists|n: int| n < k && #[trigger] proves_at(h, a, n, x),
    ensures
        n < k && proves_at(h, a, n, x),
        forall|i: int| n < i < k ==> !#[trigger] proves_at(h, a, i, x),
    decreases k,
{
    if proves_at(h, a, k - 1, x) {
        k - 1
    } else {
        let n = choose|n: int| n < k && #[trigger] proves_at(h, a, n, x);
        assert(n < k - 1);
        lemma_last_proof(h, a, x, k - 1)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The path validated last, of those it can use, is where it has to go back to.
#[verifier::spinoff_prover]
pub proof fn lemma_goes_back(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>, r: PathId)
    requires
        over_with(h, k, m, g, c),
        k.paths.paths.hist_spec().len() > 0 && k.paths.paths.hist_spec().last() == r,
    ensures
        m.contains_key(r) && usable(k.paths.paths.path(r)),
        back_to(h, c, m[r]),
{
    hide(proves_sure);
    hide(proves_at);
    let s = k.paths.paths.hist_spec();
    assert(k.paths.paths.wf() && up_to(g, c) && all_held(k, m)) by {
        reveal(over_with);
        reveal(trs_lawful);
    }
    k.paths.paths.lemma_wf();
    assert(s.contains(s[s.len() - 1]));
    assert(k.paths.paths.ever(r));
    let to = m[r];
    lemma_can_use(h, k, m, g, c, r);
    let e = choose|n: int| #[trigger] proves_at(h, c, n, to);
    assert(e < c.len()) by {
        reveal(proves_at);
    }
    let n = lemma_last_proof(h, c, to, c.len() as int);
    assert forall|i: int, y: Addr| n < i && #[trigger] proves_sure(h, c, i, y) && y != to implies !usable_sure(h, c, y) by {
        if usable_sure(h, c, y) {
            let p = lemma_must_use(h, k, m, g, c, y);
            assert(k.paths.paths.has(p)) by {
                reveal(over_with);
            }
            assert(s.contains(p));
            let z = choose|z: int| 0 <= z < s.len() && s[z] == p;
            assert(z < s.len() - 1);
            assert(ahead(s, p, r)) by {
                assert(s[z] == p && s[s.len() - 1] == r);
            }
            lemma_sure_on(h, g, c, i, y);
            assert(exists|v: int| v >= i && #[trigger] proves_at(h, g, v, to)) by {
                reveal(over_with);
                reveal(in_order);
                reveal(proved_by);
                assert(proved_by(h, g, m[p], m[r]));
            }
            let v = choose|v: int| v >= i && #[trigger] proves_at(h, g, v, to);
            lemma_proven_by(h, g, c, v, to);
            assert(v < c.len()) by {
                reveal(proves_at);
            }
            assert(false);
        }
    }
}

/// The path that the connection had to leave: it goes back.
#[verifier::spinoff_prover]
pub proof fn lemma_back(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, g: Seq<Act>, c: Seq<Act>, q: PathId, r: PathId)
    requires
        over_with(h, k, m, g, c),
        k.paths.paths.hist_spec().len() > 0 && k.paths.paths.hist_spec().last() == r,
        m.contains_key(q) && q != r && !usable(k.paths.paths.path(q)),
        on_path(h, c) == m[q],
        c.last() matches Act::Lapsed { of } && of.contains(m[q]),
    ensures
        path_back(h, c, m[r]),
{
    hide(usable_sure);
    hide(back_to);
    lemma_goes_back(h, k, m, g, c, r);
    lemma_path_of(h, k, m, g, c, q);
    if usable_sure(h, c, m[q]) {
        let p = lemma_must_use(h, k, m, g, c, m[q]);
        assert(on_addr(m, p, m[q]));
    }
    assert(m[r] != m[q]) by {
        if m[r] == m[q] {
            assert(on_addr(m, r, m[q]));
        }
    }
    assert(c.len() > 0) by {
        reveal(so_far);
    }
    reveal(may_leave);
}

} // verus!
