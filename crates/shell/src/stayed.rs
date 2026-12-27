//! A connection whose client moved to an address where it can send nothing, and which stays where it was (`master::path_kept`; RFC 9000 §9.3,
//! §14.2; carryover mm-path-act): the path there was found too small by the acts up to the packet, and no answer the server had to take says
//! else, not one in that packet either. `no_id.rs` has the other reason, that no connection ID was left; `stayed_run.rs` has the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{asked_to, lemma_since_all, no_drop};
use crate::asked_from::lemma_asks_frame;
use crate::lives::*;
use crate::master::*;
use crate::proved::*;
use crate::proved_fed::*;
use crate::went_back::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::waited::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, tr};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_out::*;
use quic::api_spec::path_run::*;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::path::usable;
use quic::path::PathState;

verus! {

// =====================================================================================================================
// The act
// =====================================================================================================================

/// Act `n` of the unit `f` says that the connection is at `to`, where it was before the packet that act `n - 1` opened from `x`; the slot's path
/// to `x` is `p`.
#[verifier::opaque]
pub open spec fn kept_off(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId) -> bool {
    &&& fed_more(h, f) && conn_proved(h, f.x, f.m, f.b) && conn_proved(h, f.y, f.m2, f.g)
    &&& 0 < f.b.len() < n < f.g.len() && f.g[n] == (Act::Path { to }) && f.g[n - 1] is Opened
    &&& so_far(f.g, f.g.take(n))
    &&& to != x && on_path(h, f.g.take(n)) == x && on_path(h, f.g.take(n - 1)) == to && on_path(h, f.g) == to
    &&& forall|m: int| f.b.len() <= m < n ==> !((#[trigger] f.g[m]) is Path)
    &&& on_addr(f.m2, p, x)
}

/// The packet came from `x`, as all of the unit do; so the connection was not at `x` before.
#[verifier::spinoff_prover]
proof fn lemma_was_off(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId)
    requires
        kept_off(h, f, n, x, to, p),
    ensures
        on_path(h, f.b) != x,
        ev_peer(h[f.g[n - 1]->Opened_at]) == x && f.g[n - 1]->Opened_p.kind is OneRtt,
{
    reveal(kept_off);
    let (b, g, lo) = (f.b, f.g, f.b.len() as int);
    lemma_basics(h, f);
    assert(g.take(lo) =~= b);
    assert(g.take(n).last() == g[n - 1] && g.take(n).drop_last() =~= g.take(n - 1));
    assert(act_by(h, f, n - 1)) by {
        reveal(acts_by);
    }
    if on_path(h, b) == x {
        assert forall|m: int| lo <= m < n - 1 implies !#[trigger] moves_off(h, g, m, x) by {
            assert(act_by(h, f, m)) by {
                reveal(acts_by);
            }
            assert(g.take(m + 1).last() == g[m] && g.take(m + 1).drop_last() =~= g.take(m));
        }
        lemma_never_off(h, g, lo, n - 1, x);
    }
}

/// No Handshake packet of its had come by then ...
#[verifier::spinoff_prover]
proof fn lemma_unshaken(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId, z: int)
    requires
        kept_off(h, f, n, x, to, p),
        val(f.y, p).mtu_failed,
        0 <= z < n,
        f.g[z] matches Act::Opened { at, p: k, .. } && k.kind is Handshake && ev_peer(h[at]) == x,
    ensures
        false,
{
    hide(sure_answer);
    reveal(kept_off);
    lemma_basics(h, f);
    assert(no_drop(f.g)) by {
        reveal(so_far);
    }
    lemma_ok_unfailed(tr(f.y.paths.paths, p));
    lemma_drops_none(f.g, z, x);
    assert(proves_sure(h, f.g, z, x));
    lemma_carried_path(h, f, x, p, z);
}

/// ... nor the answer to a challenge in 1200 bytes.
#[verifier::spinoff_prover]
proof fn lemma_unanswered(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId, z: int, i: int, d: Seq<u8>)
    requires
        kept_off(h, f, n, x, to, p),
        val(f.y, p).mtu_failed,
        sure_answer(h, f.g.take(n), z, i, d, x),
        full_dgram(h, f.g.take(n)[i]),
    ensures
        false,
{
    hide(sure_out);
    lemma_was_off(h, f, n, x, to, p);
    reveal(kept_off);
    lemma_basics(h, f);
    let (g, c) = (f.g, f.g.take(n));
    assert(no_drop(g)) by {
        reveal(so_far);
    }
    lemma_ok_unfailed(tr(f.y.paths.paths, p));
    assert(c[z] == g[z] && c.take(z) =~= g.take(z) && c.take(z + 1) =~= g.take(z + 1));
    assert(0 <= i < z) by {
        reveal(sure_out);
    }
    assert(c[i] == g[i]);
    if z == n - 1 {
        assert(due_answer(h, f, z, i, d, x));
        let (q, j) = lemma_due_new(h, f, z, i, d, x);
        assert(q == p);
        lemma_trace(h, f, p);
        lemma_answer_proves(tr(f.y.paths.paths, p), j);
    } else {
        assert(c.take(z + 2) =~= g.take(z + 2));
        assert(c[z + 1] == g[z + 1]);
        assert(sure_answer(h, g, z, i, d, x) && full_dgram(h, g[i]));
        lemma_drops_none(g, z, x);
        assert(proves_sure(h, g, z, x));
        lemma_carried_path(h, f, x, p, z);
    }
}

/// 1200 bytes were not seen to go there by then.
#[verifier::spinoff_prover]
proof fn lemma_uncarried(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId)
    requires
        kept_off(h, f, n, x, to, p),
        val(f.y, p).mtu_failed,
    ensures
        !carried_sure(h, f.g.take(n), x),
{
    hide(sure_answer);
    hide(full_dgram);
    let c = f.g.take(n);
    assert(0 < n < f.g.len()) by {
        reveal(kept_off);
    }
    if carried_sure(h, c, x) {
        let z = choose|z: int| #[trigger] proves_sure(h, c, z, x) && (c[z]->Opened_p.kind is Handshake && ev_peer(h[c[z]->Opened_at]) == x || exists|i: int, d: Seq<u8>| #[trigger]
            sure_answer(h, c, z, i, d, x) && full_dgram(h, c[i]));
        assert(c[z] == f.g[z]);
        if exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, z, i, d, x) && full_dgram(h, c[i]) {
            let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, c, z, i, d, x) && full_dgram(h, c[i]);
            lemma_unanswered(h, f, n, x, to, p, z, i, d);
        } else {
            assert(c[z] is Opened) by {
                reveal(sure_answer);
            }
            lemma_unshaken(h, f, n, x, to, p, z);
        }
    }
}

proof fn lemma_drops_none(g: Seq<Act>, z: int, x: Addr)
    requires
        no_drop(g),
    ensures
        forall|m: int| z < m < g.len() && 0 <= m ==> #[trigger] g[m] != (Act::Dropped { to: x }),
{
    assert forall|m: int| z < m < g.len() && 0 <= m implies #[trigger] g[m] != (Act::Dropped { to: x }) by {
        assert(!(g[m] is Dropped));
    }
}

/// What it had to see, the path did carry.
proof fn lemma_carried_path(h: Seq<Ev>, f: Fed, x: Addr, p: PathId, z: int)
    requires
        fed_more(h, f),
        conn_proved(h, f.y, f.m2, f.g),
        on_addr(f.m2, p, x),
        proves_sure(h, f.g, z, x),
        f.g[z]->Opened_p.kind is Handshake && ev_peer(h[f.g[z]->Opened_at]) == x || exists|i: int, d: Seq<u8>| #[trigger] sure_answer(h, f.g, z, i, d, x) && full_dgram(h, f.g[i]),
    ensures
        val(f.y, p).mtu_ok,
{
    assert(carried_sure(h, f.g, x));
    reveal(sure_full);
    let q = choose|q: PathId| #[trigger] on_addr(f.m2, q, x) && val(f.y, q).mtu_ok;
    assert(addrs_apart(f.m2));
    assert(q == p);
}

/// A path that was found to carry no 1200 bytes was found so by the acts up to the packet.
#[verifier::spinoff_prover]
pub proof fn lemma_small_here(h: Seq<Ev>, f: Fed, n: int, x: Addr, to: Addr, p: PathId)
    requires
        kept_off(h, f, n, x, to, p),
        val(f.y, p).mtu_failed,
    ensures
        too_small(h, f.g.take(n), x),
{
    hide(proven);
    hide(small_at);
    hide(carried_sure);
    lemma_uncarried(h, f, n, x, to, p);
    reveal(kept_off);
    let (g, c) = (f.g, f.g.take(n));
    assert(exists|i: int| #[trigger] small_at(h, g, i, x)) by {
        reveal(small_told);
    }
    let i = choose|i: int| #[trigger] small_at(h, g, i, x);
    lemma_small_by(h, g, c, i, x);
    assert(proven(h, c, x)) by {
        reveal(small_at);
        reveal(proven);
        let a = c.take(i);
        let v = choose|v: int| #[trigger] proves_at(h, a, v, x);
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= a);
        }
        lemma_proves_grows(h, a, c, v, x);
        assert(proves_at(h, c, v, x));
    }
    assert(no_drop(c)) by {
        reveal(so_far);
        assert forall|m: int| 0 <= m < c.len() implies !((#[trigger] c[m]) is Dropped) by {
            assert(!(g[m] is Dropped));
        }
    }
    lemma_proven_valid(h, c, x);
}

} // verus!
