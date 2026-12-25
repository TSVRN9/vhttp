//! Whatever a transmit sent but closes, it sent for a connection that was open when the unit began, and whose record was then `clean`: nothing
//! it had received must have ended it (D2, docs/master-theorem.md). The record is so still when the unit ends, open or not.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::p9c::close_frame_spec;
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::{clean, unbroken};
use quictls::pkts_run::lemma_pkts_step;
use quictls::unbroken::lemma_clean_sent;
use quictls::why_known::{lemma_known_step, one_call, why_told};

verus! {

/// Of the datagrams `q` sent, those from the `n`-th on are closes only, or its record is clean.
#[verifier::opaque]
pub open spec fn clean_since(q: SpecQuicServer, n: int) -> bool {
    forall|i: int| n <= i < sent_log(q).len() && !only_closes(#[trigger] sent_log(q)[i]) ==> clean(q)
}

/// The states of a transmit unit: `n` datagrams had gone at its start.
pub open spec fn mid_clean(a: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& why_told(q)
    &&& pkts_told(q)
    &&& clean(a) ==> clean(q)
    &&& q.v_conn_spec().v_phase_spec() is Open ==> a.v_conn_spec().v_phase_spec() is Open
    &&& sent_log(a).len() <= sent_log(q).len()
    &&& forall|i: int| sent_log(a).len() <= i < sent_log(q).len() && !only_closes(#[trigger] sent_log(q)[i]) ==> a.v_conn_spec().v_phase_spec() is Open
}

/// One `transmit`.
#[verifier::spinoff_prover]
proof fn lemma_one_clean(a: SpecQuicServer, q: SpecQuicServer, now: u64, b: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        mid_clean(a, q),
        transmit_step(q, now, b, r, out),
    ensures
        mid_clean(a, b),
{
    assert(one_call(q, b));
    lemma_known_step(q, b);
    lemma_pkts_step(q, b);
    if clean(a) {
        lemma_clean_sent(q, now, b, r, out);
    }
    let d = lemma_one_sent(q, now, b, r, out);
    assert forall|i: int| sent_log(a).len() <= i < sent_log(b).len() && !only_closes(#[trigger] sent_log(b)[i]) implies a.v_conn_spec().v_phase_spec() is Open by {
        if i < sent_log(q).len() {
            assert(sent_log(b)[i] == sent_log(q)[i]);
        } else {
            assert(sent_log(b)[i] == d.packets);
            if !(q.v_conn_spec().v_phase_spec() is Open) {
                assert forall|m: int, x: int| 0 <= m < d.packets.len() && 0 <= x < d.packets[m].frames.len() implies
                    #[trigger] d.packets[m].frames[x] is ConnectionClose by {}
            }
        }
    }
}

proof fn lemma_chain_clean(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        why_told(chain[0]),
        pkts_told(chain[0]),
        0 <= j <= paths.len(),
    ensures
        mid_clean(chain[0], chain[j]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_clean(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        lemma_one_clean(chain[0], chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
    }
}

/// A transmit unit.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_clean(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        why_told(old.slots[slot].q),
        pkts_told(old.slots[slot].q),
        unbroken(old.slots[slot].q),
    ensures
        clean_since(new.slots[slot].q, sent_log(old.slots[slot].q).len() as int),
        forall|i: int| sent_log(old.slots[slot].q).len() <= i < sent_log(new.slots[slot].q).len() && !only_closes(
            #[trigger] sent_log(new.slots[slot].q)[i],
        ) ==> old.slots[slot].q.v_conn_spec().v_phase_spec() is Open,
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_clean(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_one_clean(chain[0], chain[k], now, chain[k + 1], None, Seq::empty());
    }
    reveal(clean_since);
}

} // verus!
