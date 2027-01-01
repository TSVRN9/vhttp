//! The probe timeout of a connection with one path, exactly: what the upper bound of a closing period starts from (`Duty::Wake` of a
//! connection that is ending; `gone_kept::lemma_pto_tail` has the lower one).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_api::SpecRecovery;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_pto_spec;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// The longest PTO over slots that are all slot 0 is slot 0's.
proof fn lemma_max_zero(v: SpecRecovery, ids: Seq<PathId>, mad: u64)
    requires
        ids.len() > 0,
        forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] == 0,
    ensures
        quic::conn::pto_max(v, ids, mad) == rtt_base(v.rtt[0], mad, PacketKind::OneRtt),
    decreases ids.len(),
{
    reveal(quic::conn::pto_max);
    let d = ids.drop_last();
    assert(ids.last() == 0);
    if d.len() > 0 {
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] == 0 by {
            assert(d[i] == ids[i]);
        }
        lemma_max_zero(v, d, mad);
    } else {
        reveal_with_fuel(quic::conn::pto_max, 2);
    }
}

/// A slot with path 0 alone has path 0's probe timeout.
#[verifier::spinoff_prover]
pub proof fn lemma_pto_one(n: SpecSlot)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        forall|p: PathId| #[trigger] n.addrs.contains_key(p) <==> p == 0,
    ensures
        ({
            let b = n.q.h3s.conn;
            b.v_pto_spec() == rtt_base(b.ld.now_state().v.rtt[0], b.v_peer_mad_spec(), PacketKind::OneRtt)
        }),
{
    let b = n.q.h3s.conn;
    let (w, mad) = (b.ld.now_state().v, b.v_peer_mad_spec());
    reveal(quic::conn::conn_ld_ok);
    lemma_unfold_v_pto_spec(b);
    let ps = b.paths.paths;
    quic::api_spec::conn_paths::lemma_conn_paths(b);
    assert(ps.has(0)) by {
        assert(n.addrs.contains_key(0));
        assert(n.addrs.dom().contains(0));
    }
    let ids = quic::api_spec::evict::slots(ps.ids());
    assert forall|i: int| 0 <= i < ids.len() implies #[trigger] ids[i] == 0 by {
        let q = ps.ids()[i];
        assert(ps.ids().contains(q));
        assert(ps.has(q));
        assert(n.addrs.dom().contains(q));
        assert(n.addrs.contains_key(q));
        assert(q == 0);
        assert(ids[i] == quic::api_spec::evict::path_slot(q));
    }
    assert(ps.ids().contains(0));
    assert(ids.len() > 0);
    lemma_max_zero(w, ids, mad);
}

} // verus!
