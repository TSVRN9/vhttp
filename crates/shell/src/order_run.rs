//! `order_done::done` at every view of every run: by induction over the units, as `paths_all` has `view_all` there. A unit that reads no
//! datagram sends only above every number that a frame named (RFC 9000 §12.3, RFC 9002 §A.3: `largest_acked_packet` is below what is next).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_ack::lemma_pkt_flown;
use crate::judged_run::lemma_flights_cat;
use crate::master::*;
use crate::order_done::*;
use crate::paths_packet::{ledger, space_tab, view_all};
use crate::paths_quiet::*;
use crate::recs::{flights, recorded, tied};
use crate::ruling::{risen, unnamed};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_above::{above, lemma_sent_above};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_before;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_take;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_rest_range;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// A packet sent from step `o` on is of a space that recovery still used at step `o` (RFC 9001 §4.9).
proof fn lemma_sent_in_use(r: LdRun, o: int, n: int, x: int)
    requires
        ld_ok(r),
        0 <= o <= n <= r.steps.len(),
        sents(r.steps.take(o)).len() <= x < sents(r.steps.take(n)).len(),
    ensures
        r.at(o).v.space_gen[sp(sents(r.steps.take(n))[x].0)] == 0,
    decreases n - o,
{
    if o < n {
        lemma_sents_take(r.steps, n - 1);
        let ys = sents(r.steps.take(n - 1));
        if x < ys.len() {
            assert(sents(r.steps.take(n))[x] == ys[x]);
            lemma_sent_in_use(r, o, n - 1, x);
        } else {
            let act = r.steps[n - 1].act;
            assert(act is Sent);
            let k = act->Sent_k;
            assert(ld_step(r.at(n - 1), act, r.steps[n - 1].to)) by {
                reveal(ld_ok);
            }
            assert(sents(r.steps.take(n))[x].0 == k);
            lemma_rest_range(r, o, n - 1, k);
        }
    }
}

/// So what the steps since sent is above every number that the acts before them named (`home_rtt::lemma_risen` on every path).
#[verifier::spinoff_prover]
proof fn lemma_risen_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, r.at(o), m0),
        quiet_from(h, b, t, r, o, m),
    ensures
        risen(h, b, t),
{
    let n = r.steps.len() as int;
    let (fs, gs) = (flights(h, b), flights(h, t));
    lemma_flights_cat(h, b, t);
    assert(ld_ok(r) && 0 <= o <= n && sents(r.steps.take(o)).len() == fs.len() && tied(sents(r.steps), flights(h, b + t), m)) by {
        reveal(crate::paths_packet::ledger);
    }
    assert(r.steps.take(n) =~= r.steps);
    reveal(risen);
    assert forall|j: int| 0 <= j < pkts(h, t).len() && (#[trigger] pkts(h, t)[j]).counts implies unnamed(h, b, pkts(h, t)[j]) by {
        let p = pkts(h, t)[j];
        let y = lemma_pkt_flown(h, t, j);
        let v = fs.len() + y;
        assert((fs + gs)[v] == gs[y]);
        assert(sents(r.steps).len() == fs.len() + gs.len() && recorded(sents(r.steps)[v], gs[y], m)) by {
            reveal(tied);
        }
        assert(sents(r.steps)[v].0 == p.k);
        lemma_sent_in_use(r, o, n, v);
        lemma_sent_above(r, o, n, v);
        assert(r.at(o).la[sp(p.k)] == top_named(frames_in(h, b), p.k)) by {
            reveal(crate::paths_packet::space_tab);
            assert(r.at(o).v.space_gen[sp(p.k)] == 0);
        }
    }
}

/// A unit that reads no datagram keeps it.
pub proof fn lemma_quiet_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, r.at(o), m0),
        quiet_from(h, b, t, r, o, m),
        done(h, cfg, l, b),
    ensures
        done(h, cfg, l, b + t),
{
    lemma_risen_quiet(h, cfg, l, b, t, r, o, m0, m);
    assert forall|v: int| 0 <= v < t.len() implies !((#[trigger] t[v]) is Opened) by {}
    lemma_done_unopened(h, cfg, l, b, t);
}

} // verus!
