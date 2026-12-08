//! The view copies of the refusal predicates (`v_*_refusal`, api_spec/qs_ensures.rs, which `tools/sc_rel.py` writes from
//! the originals in server/mod.rs) are the originals: each lemma proves `v_X(view) == X(exec)` for every argument whose
//! reads match. `sc_rel --check` is the drift catch (the copy stays textually the original's); these lemmas carry the
//! equality (rule 4: no script carries it). `quic::conn::api_lemmas::lemma_view_refusal_reads` is the connection half.
#![allow(unused_imports, dead_code)]
use vstd::prelude::*;

use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use quic::conn::api_lemmas::{lemma_view_refusal_reads, view_of};
use tls::api_spec::SpecTls;
use tls::server::SpecServerHs;

verus! {

/// The server fields the refusal predicates read are the view's.
spec fn refusal_reads_match(q: QuicServer, w: SpecQuicServer) -> bool {
    &&& w.tls.hs == q.hs@
    &&& w.v_conn_spec() == view_of(q.conn_spec())
    &&& w.fed_i == q.fed_i
    &&& w.fed_h == q.fed_h
}

proof fn lemma_v_report_code_eq(code: u64)
    ensures
        v_report_code(code) == report_code(code),
{
}

proof fn lemma_v_spec_key_events_eq(ev: Seq<SpecTlsEvent>)
    ensures
        v_spec_key_events(ev) == spec_key_events(ev),
{
}

proof fn lemma_v_past_received_eq(c: Connection, k: PacketKind, end: nat)
    ensures
        v_past_received(view_of(c), k, end) == past_received(c, k, end),
{
    lemma_view_refusal_reads(c);
    if past_received(c, k, end) {
        let p = choose|p: nat| p >= end && #[trigger] c.crypto_received(k, p);
        assert(view_of(c).v_crypto_received(k, p));
    }
    if v_past_received(view_of(c), k, end) {
        let p = choose|p: nat| p >= end && #[trigger] view_of(c).v_crypto_received(k, p);
        assert(c.crypto_received(k, p));
    }
}

proof fn lemma_v_tls_unconsumed_eq(q: QuicServer, w: SpecQuicServer, l: Level, k: PacketKind)
    requires
        refusal_reads_match(q, w),
    ensures
        v_tls_unconsumed(w, l, k) == tls_unconsumed(q, l, k),
{
    lemma_v_past_received_eq(q.conn_spec(), k, tls_fed(q, l));
}

proof fn lemma_v_key_changes_refusal_eq(q: QuicServer, w: SpecQuicServer, ev: Seq<SpecTlsEvent>)
    requires
        refusal_reads_match(q, w),
    ensures
        v_key_changes_refusal(w, ev) == key_changes_allowed_err(q, ev),
{
    lemma_v_spec_key_events_eq(ev);
    lemma_v_tls_unconsumed_eq(q, w, Level::Initial, PacketKind::Initial);
    lemma_v_tls_unconsumed_eq(q, w, Level::Handshake, PacketKind::Handshake);
}

proof fn lemma_v_tp_refusal_eq(c: Connection, b: Seq<u8>)
    ensures
        v_tp_refusal(view_of(c), b) == tp_allowed_err(c, b),
{
    lemma_view_refusal_reads(c);
}

proof fn lemma_v_complete_refusal_eq(c: Connection)
    ensures
        v_complete_refusal(view_of(c)) == complete_allowed_err(c),
{
    lemma_view_refusal_reads(c);
}

proof fn lemma_v_apply_refusal_eq(q: QuicServer, w: SpecQuicServer, ev: Seq<SpecTlsEvent>, code: u64)
    requires
        refusal_reads_match(q, w),
    ensures
        v_apply_refusal(w, ev, code) == apply_allowed_err(q, ev, code),
{
    lemma_v_key_changes_refusal_eq(q, w, ev);
    lemma_v_complete_refusal_eq(q.conn_spec());
    assert forall|i: int| 0 <= i < ev.len() && ev[i] is PeerParams implies v_tp_refusal(
        w.v_conn_spec(),
        ev[i]->PeerParams_0,
    ) == tp_allowed_err(q.conn_spec(), ev[i]->PeerParams_0) by {
        lemma_v_tp_refusal_eq(q.conn_spec(), ev[i]->PeerParams_0);
    }
}

proof fn lemma_v_feed_refusal_eq<'a>(
    q: QuicServer<'a>,
    w: SpecQuicServer,
    h: ServerHandshake<'a>,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    l: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    code: u64,
)
    requires
        refusal_reads_match(q, w),
    ensures
        v_feed_refusal(w, h@, cfg, tp, l, data, rand, code) == feed_allowed_err(q, h, cfg, tp, l, data, rand, code),
{
    let step = spec_on_crypto(cfg, tp, q.hs@, l, data, rand);
    if let Ok(evs) = step.1 {
        let q2 = QuicServer { hs: h, ..q };
        let w2 = SpecQuicServer { tls: SpecTls { hs: h@, ..w.tls }, ..w };
        assert(refusal_reads_match(q2, w2));
        lemma_v_apply_refusal_eq(q2, w2, evs, code);
    }
    lemma_v_report_code_eq(match step.1 { Err(e) => e, Ok(_) => 0 });
}

} // verus!
