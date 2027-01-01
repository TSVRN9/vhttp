//! What a connection that is not open does after it has sent a CONNECTION_CLOSE, on whatever path (`act_ok::order_left`, row
//! mm-rec-paths): its clock reads and datagrams find the reason of that close, and nothing of an open connection comes (`master::shuts`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::act_ok::is_turning;
use crate::exact::*;
use crate::heard::is_rx;
use crate::lives::*;
use crate::master::*;
use crate::quits_told::{lemma_close_shuts, lemma_unit_still, still_act, up};
use crate::theorem::*;
use crate::woven::*;
use quic::datagram::SpecOutPacket;

verus! {

/// At view `i` no open connection leads life `j`, and what it sent then or later, its act `q`, comes at or before its act `n`.
pub open spec fn shut_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, i: int, q: int) -> bool {
    &&& 0 <= i <= units.len()
    &&& 0 <= j < led_of(run, units, i).0.ls.len()
    &&& !up(run, units, i, j)
    &&& whole_of(run, units, i)[j].len() <= q <= n < whole_of(run, units, units.len() as int)[j].len()
    &&& whole_of(run, units, units.len() as int)[j][q] is Sent
}

/// Act `n` of life `j` is, or follows, a datagram sent after its connection was open.
pub open spec fn shut_sent(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    exists|i: int, q: int| #[trigger] shut_at(run, units, j, n, i, q)
}

/// Where the order of the acts is proved on every path (`act_ok::order_left`).
#[verifier::opaque]
pub open spec fn walked_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    crate::order_run::viewed(run, units, j, n) || shut_sent(run, units, j, n)
}

/// From a view at which no open connection leads a life on, it takes nothing in and only closes.
#[verifier::spinoff_prover]
proof fn lemma_still_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, i: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        !up(run, units, i, j),
    ensures
        j < led_of(run, units, k).0.ls.len(),
        !up(run, units, k, j),
        whole_of(run, units, i)[j].len() <= whole_of(run, units, k)[j].len(),
        forall|v: int| whole_of(run, units, i)[j].len() <= v < whole_of(run, units, k)[j].len() ==> still_act(#[trigger] whole_of(run, units, k)[j][v]),
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        lemma_still_on(h, cfg, run, units, j, i, k - 1);
        let xs = lemma_unit_still(h, cfg, run, units, k - 1, j);
        let (a, b) = (whole_of(run, units, k - 1)[j], whole_of(run, units, k)[j]);
        assert forall|v: int| whole_of(run, units, i)[j].len() <= v < b.len() implies still_act(#[trigger] b[v]) by {
            if v < a.len() {
                assert(b[v] == a[v]);
            } else {
                assert(b[v] == xs[v - a.len()]);
            }
        }
    }
}

/// Datagrams of closes and clock reads after them satisfy `shuts`, with the reason of the first.
#[verifier::spinoff_prover]
proof fn lemma_tail_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: int, n: int)
    requires
        closes_known(h, cfg, l),
        0 <= q <= n < l.acts.len(),
        l.acts[q] is Sent,
        forall|v: int| q <= v < l.acts.len() ==> still_act(#[trigger] l.acts[v]),
        is_turning(l.acts[n]),
    ensures
        shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    assert(still_act(l.acts[q]) && still_act(l.acts[n]));
    assert forall|m: int| q <= m < l.acts.len() && (#[trigger] l.acts[m]) is Sent implies only_closes(l.acts[m]->Sent_ps) by {
        assert(still_act(l.acts[m]));
    }
    assert(quits(l.acts, n)) by {
        assert forall|m: int| n <= m < l.acts.len() implies still_act(#[trigger] l.acts[m]) by {}
    }
    let ps = l.acts[q]->Sent_ps;
    assert(dgram_closes(h, cfg, l, l.acts.take(q), ps));
    if l.acts[n] is Sent {
        assert(quits(l.acts, n));
        assert(dgram_closes(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps));
        crate::quits_told::lemma_close_shuts(h, cfg, l, n);
    } else {
        let a = l.acts.take(n);
        assert(ps[0].frames[0] is ConnectionClose);
        assert(a.take(q) =~= l.acts.take(q));
        assert(!works_on(a, q)) by {
            if works_on(a, q) {
                let v = choose|v: int| q <= v < a.len() && #[trigger] live_act(a[v]);
                assert(a[v] == l.acts[v] && still_act(l.acts[v]));
            }
        }
        assert(shut_from(h, cfg, l, a, q));
        assert(!works_on(l.acts, n)) by {
            if works_on(l.acts, n) {
                let v = choose|v: int| n <= v < l.acts.len() && #[trigger] live_act(l.acts[v]);
                assert(still_act(l.acts[v]));
            }
        }
        reveal(shuts);
    }
}

/// So of every act that `shut_sent` says.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        closes_known(h, cfg, l),
        shut_sent(run, units, j, n),
        l.acts == whole_of(run, units, units.len() as int)[j],
        is_turning(l.acts[n]),
    ensures
        shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    hide(server_ok_run);
    let (i, q) = choose|i: int, q: int| #[trigger] shut_at(run, units, j, n, i, q);
    assert(shut_at(run, units, j, n, i, q));
    lemma_still_on(h, cfg, run, units, j, i, units.len() as int);
    assert forall|v: int| q <= v < l.acts.len() implies still_act(#[trigger] l.acts[v]) by {}
    lemma_tail_shuts(h, cfg, l, q, n);
}

} // verus!
