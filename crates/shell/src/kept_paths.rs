//! The server forgets no path of a connection (`master::Act::Dropped`): quic's table can evict one (`Paths::evict_for_new`), but nothing calls
//! that yet (carryovers sc-cf-path-evict), and a datagram from a further address is passed over (`master::takes_from`). So no life has the act,
//! and at every view of a run each path that a connection ever had is there. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, slot_amp};
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::plain_acts;
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// No connection of `s` ever had a path that it has not now.
#[verifier::opaque]
pub open spec fn paths_kept(s: SpecServer) -> bool {
    forall|c: ConnId, p: PathId| s.slots.contains_key(c) && #[trigger] s.slots[c].q.h3s.conn.paths.paths.ever(p) ==> s.slots[c].q.h3s.conn.paths.paths.has(p)
}

#[verifier::spinoff_prover]
pub proof fn lemma_paths_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        paths_kept(run[k]),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_amps_upto(h, cfg, run, units, k);
    lemma_slots_on_paths(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert forall|c: ConnId, p: PathId| s.slots.contains_key(c) && #[trigger] s.slots[c].q.h3s.conn.paths.paths.ever(p) implies s.slots[c].q.h3s.conn.paths.paths.has(p) by {
        assert(w.who.contains_key(c));
        assert(slot_amp(h, s, w, c)) by {
            reveal(amps_told);
        }
        assert(s.slots[c].addrs.contains_key(p)) by {
            reveal(amp_told);
        }
        assert(slot_on_paths(s.slots[c])) by {
            reveal(slots_on_paths);
        }
        lemma_conn_paths(s.slots[c].q.v_conn_spec());
        assert(conn_paths(s.slots[c].q.v_conn_spec()).contains(p));
    }
    reveal(paths_kept);
}

/// A life with loss recovery's acts has no `Dropped`, if it has none without.
#[verifier::opaque]
pub open spec fn none_dropped(l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> !((#[trigger] l.acts[n]) is Dropped)
}

#[verifier::spinoff_prover]
pub proof fn lemma_none_dropped(l: Life, m: Life)
    requires
        same_life(l, m),
        plain_acts(l.acts),
    ensures
        none_dropped(m),
{
    reveal(same_life);
    reveal(plain_acts);
    reveal(none_dropped);
    assert forall|i: int| 0 <= i < m.acts.len() implies !((#[trigger] m.acts[i]) is Dropped) by {
        if m.acts[i] is Dropped {
            let n = lemma_place(l.acts, m.acts, i);
            assert(blank(l.acts[n]) == blank(m.acts[i]));
        }
    }
}

} // verus!
