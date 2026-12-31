//! `met_waits::waits_placed` of every path of a slot's table, over the two kinds of unit: one that adds no challenge to any
//! history, and a transmit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_unit::{all_sent, starts};
use crate::chal_went::settled_on;
use crate::master::*;
use crate::met_table::table_told;
use crate::met_waits::waits_placed;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
use quic::amp::AmpEv;
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::datagram::PathId;
use quic::path::Paths;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Each path that has an address has the waits of its challenges at their places among `a`.
#[verifier::opaque]
pub open spec fn waits_table(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Paths, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) ==> waits_placed(h, cfg, l, a, tr(ps, q), m[q])
}

/// No challenge is sent of `q` from `ps` to `ps2`: it kept its address and its history gained none, or it has sent none ever.
pub open spec fn quiet_path(ps: Paths, ps2: Paths, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, q: PathId) -> bool {
    ||| m.contains_key(q) && m2[q] == m[q] && tr(ps, q).is_prefix_of(tr(ps2, q)) && forall|i: int|
        tr(ps, q).len() <= i < tr(ps2, q).len() ==> !((#[trigger] tr(ps2, q)[i]) is Asked)
    ||| forall|i: int| 0 <= i < tr(ps2, q).len() ==> !((#[trigger] tr(ps2, q)[i]) is Asked)
}

/// A unit that sends no challenge keeps it.
pub proof fn lemma_waits_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, ps: Paths, ps2: Paths, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>)
    requires
        waits_table(h, cfg, l, a, ps, m),
        a.is_prefix_of(b),
        forall|q: PathId| #[trigger] m2.contains_key(q) ==> quiet_path(ps, ps2, m, m2, q),
    ensures
        waits_table(h, cfg, l, b, ps2, m2),
{
    hide(waits_until);
    reveal(waits_table);
    assert forall|q: PathId| #[trigger] m2.contains_key(q) implies waits_placed(h, cfg, l, b, tr(ps2, q), m2[q]) by {
        assert(quiet_path(ps, ps2, m, m2, q));
        if m.contains_key(q) && m2[q] == m[q] && tr(ps, q).is_prefix_of(tr(ps2, q)) && forall|i: int|
            tr(ps, q).len() <= i < tr(ps2, q).len() ==> !((#[trigger] tr(ps2, q)[i]) is Asked) {
            crate::met_waits::lemma_waits_grown(h, cfg, l, a, b, tr(ps, q), tr(ps2, q), m[q]);
        } else {
            reveal(waits_placed);
        }
    }
}

/// A transmit keeps it, from a view where the server is on the path the acts are on, which has not failed.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_transmit(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s0: SpecSlot, now: u64, n0: int,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>, r: LdRun, o: int)
    requires
        b.len() > 0,
        crate::amps::no_drop(b),
        starts(h, cfg, l, b, s0.q, s0.addrs, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        all_sent(h, xs, now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v && xs[v]->Sent_ps == chain[v + 1].h3s.conn.v_out_log().last().packets,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        addrs_apart(s0.addrs),
        s0.q.h3s.conn.paths.paths.wf(),
        table_told(h, b, s0.q.h3s.conn.paths.paths, s0.addrs),
        waits_table(h, cfg, l, b, s0.q.h3s.conn.paths.paths, s0.addrs),
    ensures
        waits_table(h, cfg, l, weave(r, s0.addrs, true, o, b, xs, xs.len() as int), chain[xs.len() as int].h3s.conn.paths.paths, s0.addrs),
{
    hide(waits_until);
    let (m, i, ps) = (s0.addrs, xs.len() as int, s0.q.h3s.conn.paths.paths);
    reveal(waits_table);
    reveal(table_told);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies waits_placed(h, cfg, l, weave(r, m, true, o, b, xs, i),
        tr(chain[i].h3s.conn.paths.paths, q), m[q]) by {
        assert(ps.has(q));
        assert(crate::met_paths::met_told(h, b, ps.path(q), m[q]));
        assert(waits_placed(h, cfg, l, b, tr(ps, q), m[q]));
        crate::met_chain::lemma_met_chain(h, b, s0, now, n0, chain, paths, xs, r, o, i, q);
        assert(chain[i].h3s.conn.paths.paths.has(q));
        assert(tr(ps, q) == ps.path(q).amp_trace) by {
            crate::met_chain::lemma_at(ps, q);
        }
        crate::met_waits_chain::lemma_waits_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, i, q);
    }
}

} // verus!
