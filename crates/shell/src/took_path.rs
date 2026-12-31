//! The connection that a unit ended, of a client that stayed, has one path (for `uses_took`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_kept::ends_unit;
use crate::home_rtt::stayed;
use crate::theorem::*;
use quic::route::ConnId;

verus! {

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_packet_path(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int, c: ConnId, j: int, x: crate::theorem::Addr)
    requires
        server_ok_run(g, cfg, run, units),
        0 <= i <= units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        stayed(g, led_of(run, units, i).0, j, x),
    ensures
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    crate::gone_told::lemma_who_back(g, cfg, run, units, m + 1, i, c);
    crate::gone_home::lemma_stayed_to(g, cfg, run, units, m + 1, i, j, x);
    assert(run_ok(g, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::gone_home::lemma_one_path(g, cfg, run, units, m + 1, c, x);
}

} // verus!
