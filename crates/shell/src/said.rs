//! The master theorem's clause A on the wire: every STREAM frame the server sends carries, at its offset, the bytes h3 emitted
//! on its stream (`dgram_said`), which are the response the request there is owed (`replied`) or our control stream's SETTINGS
//! and GOAWAY frames (`conn_own_ok`). It follows from the run's other clauses (`lemma_wire_ok`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::{lemma_moved_answered, lemma_moved_held};
#[cfg(verus_keep_ghost)]
use crate::handler::{spec_answer, ALLOW_NAME, ALLOW_VALUE, CT_NAME, CT_VALUE, RESPONSE_BODY};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::{empty_response, fields_size, resp_fields, response_wire};
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, SpecReqEvent};
#[cfg(verus_keep_ghost)]
use h3::message::{http_scheme, SpecRequest, SpecRequestHead};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use quic::h3s_said::{dgram_said, em_fits, lemma_own_fits};
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::said::lemma_transmit_said;

verus! {

/// The datagrams of a transmit unit on `slot`, `chain`'s states around each: the `k`-th, which `sent_at` records in the
/// history as `transmit_step` sealed it, says what h3 had emitted before the unit; sending emits nothing.
pub open spec fn chain_said(em: spec_fn(u64) -> Seq<u8>, chain: Seq<SpecQuicServer>) -> bool {
    forall|k: int| 0 <= k < chain.len() - 2 ==> dgram_said(em, (#[trigger] chain[k + 1]).h3s.conn.v_out_log().last())
}

/// `chain_said` of a transmit unit's sends.
pub open spec fn sends_said(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths)
        && chain_said(old.slots[slot].q.h3s.emitted, chain)
}

/// Every datagram the run sends (a transmit unit is the only one that sends) carries in its STREAM frames what h3 emitted.
#[verifier::opaque]
pub open spec fn wire_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int|
        #![trigger units[i]]
        0 <= i < units.len() ==> (units[i] matches Unit::Transmit { slot, now } ==> sends_said(run[i], slot, now, run[i + 1]))
}

/// The responses this server gives are short.
proof fn lemma_answer_short(names: Seq<Seq<u8>>, q: SpecRequest)
    ensures
        h3::api::h3_resp_write_max(spec_answer(names, q)) <= 0x1000,
{
    let r = spec_answer(names, q);
    let f = resp_fields(r);
    assert(r.headers.len() <= 1);
    reveal_with_fuel(fields_size, 3);
    if r.headers.len() == 0 {
        assert(f.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    } else {
        assert(f.drop_last().drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
        assert(f.last() == r.headers[0]);
    }
}

proof fn lemma_empty_short(status: u16)
    ensures
        h3::api::h3_resp_write_max(empty_response(status)) <= 0x1000,
{
    let f = resp_fields(empty_response(status));
    reveal_with_fuel(fields_size, 2);
    assert(f.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
}

/// What a connection of this server emitted fits its streams (RFC 9000 §4.5).
pub proof fn lemma_conn_fits(cfg: SpecConfig, v: SpecH3Server)
    requires
        conn_replied(cfg, v),
        h3s_held_ok(v),
    ensures
        em_fits(v),
{
    reveal(conn_replied);
    lemma_own_fits(v);
    assert forall|x: u64| x % 4 == 0 implies (#[trigger] v.v_emitted(x)).len() <= 0x1000 by {
        let (hd, em) = (v.v_heard(x), v.v_emitted(x));
        assert(replied(cfg, hd, em));
        lemma_reply_short(cfg, hd);
        if em.len() > 0 {
            assert(response_wire(em, reply_to(cfg, hd)->0));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_head_short(cfg: SpecConfig, q: SpecRequestHead)
    ensures
        h3::api::h3_resp_write_max(reply(cfg, q)) <= 0x1000,
{
    hide(h3::api::h3_resp_write_max);
    hide(spec_answer);
    hide(empty_response);
    hide(http_scheme);
    hide(cert_names);
    match q {
        SpecRequestHead::Connect { .. } => lemma_empty_short(501),
        SpecRequestHead::Request(r) => {
            lemma_empty_short(421);
            lemma_answer_short(cert_names(cfg), r);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reply_short(cfg: SpecConfig, hd: Seq<u8>)
    ensures
        reply_to(cfg, hd) matches Some(r) ==> h3::api::h3_resp_write_max(r) <= 0x1000,
{
    hide(h3::api::h3_resp_write_max);
    hide(reply);
    hide(empty_response);
    hide(rfc_request_stream);
    lemma_empty_short(431);
    let r = rfc_request_stream(hd, false);
    if r.0.len() > 0 {
        if let SpecReqEvent::Head(q) = r.0[0] {
            lemma_head_short(cfg, q);
        }
    }
}

/// The first `n` sends of a transmit unit: each says what h3 had emitted, and what the next needs stays.
proof fn lemma_chain_said(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<
    PathId,
>, n: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        conn_replied(old.cfg, old.slots[slot].q.h3s),
        h3s_held_ok(old.slots[slot].q.h3s),
        0 <= n <= chain.len() - 2,
    ensures
        conn_replied(old.cfg, chain[n].h3s),
        h3s_held_ok(chain[n].h3s),
        chain[n].h3s.emitted == old.slots[slot].q.h3s.emitted,
        forall|k: int|
            0 <= k < n ==> dgram_said(old.slots[slot].q.h3s.emitted, (#[trigger] chain[k + 1]).h3s.conn.v_out_log().last()),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_chain_said(old, slot, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k));
        let bytes = new.hist[old.hist.len() + k]->Sent_bytes;
        let (a, b) = (chain[k], chain[k + 1]);
        assert(transmit_step(a, now, b, Some(paths[k]), bytes));
        assert(conn_moved(cert_names(old.cfg), a, b));
        lemma_moved_held(cert_names(old.cfg), a, b);
        lemma_moved_answered(old.cfg, a, b);
        lemma_conn_fits(old.cfg, a.h3s);
        reveal(conn_replied);
        lemma_transmit_said(a, now, b, paths[k], bytes);
        assert forall|j: int| 0 <= j < n implies dgram_said(
            old.slots[slot].q.h3s.emitted,
            (#[trigger] chain[j + 1]).h3s.conn.v_out_log().last(),
        ) by {
            if j == k {
                assert(chain[j + 1] == b);
            }
        }
    }
}

/// `wire_ok`, from the run's units and what holds of the connections at each view.
pub proof fn lemma_wire_ok(run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        forall|i: int| 0 <= i < units.len() ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]),
        requests_ok(run),
        answers_ok(run),
    ensures
        wire_ok(run, units),
{
    reveal(wire_ok);
    assert forall|i: int| #![trigger units[i]] 0 <= i < units.len() implies (units[i] matches Unit::Transmit {
        slot,
        now,
    } ==> sends_said(run[i], slot, now, run[i + 1])) by {
        if let Unit::Transmit { slot, now } = units[i] {
            let (old, new) = (run[i], run[i + 1]);
            assert(unit_ok(old, units[i], new));
            assert(sent_ok(old, slot, now, new));
            reveal(requests_ok);
            reveal(answers_ok);
            assert(slots_held(old) && slots_answered(old));
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_said(old, slot, now, new, chain, paths, chain.len() - 2);
        }
    }
}

} // verus!
