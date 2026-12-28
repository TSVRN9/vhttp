//! Catalog class C10: what a stranger can make the server keep grows only on a packet that opened. A connection (slot)
//! begins with a client's Initial whose first packet opens under the keys its connection ID gives, past the admission
//! (`initial_adm`: a token of ours once handshakes pile up). An address is held for a connection only with a packet of
//! that datagram processed, and never by one that is closing or over. The route table (`CidTable`) moves only on the
//! shell's calls for a slot that is there, never on a datagram. The paths are the addresses (`slots_on_paths`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::led_of;
#[cfg(verus_keep_ghost)]
use crate::home_pto::lemma_view_in;
#[cfg(verus_keep_ghost)]
use crate::home_room::lemma_has_rs;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units_g::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::conn_fed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::lemma_accept_opened;
use quic::codes::MAX_CID_LEN;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_long_header, LongType, SpecHeader};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_open_datagram;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::accept_mid_kp;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accept_keys, accepted_ok, receive_step};
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::{feds_on, lemma_feds_receive};

verus! {

/// Datagram `d` holds a client's Initial that opens: at least 1200 bytes (RFC 9000 §14.1), and its first packet, under the
/// Initial keys of the Destination Connection ID of its header (RFC 9001 §5.2), is an Initial for that ID, of 8 bytes or
/// more (§7.2) and at most 20.
pub open spec fn opened_initial(d: Seq<u8>) -> bool {
    let rx = rfc_open_datagram(d, accept_keys(d), seq![None, None, None]);  // rfc-quantity: seq!: the largest packet number received in each space, none before the first datagram (RFC 9000 §17.1)
    let p = if rx.packets.len() > 0 {
        rx.packets[0]
    } else {
        rx.error->Some_0.1
    };
    &&& d.len() as usize >= MIN_INITIAL_DATAGRAM
    &&& rx.packets.len() > 0 || rx.error is Some
    &&& p.kind is Initial && 8 <= p.dcid.len() <= MAX_CID_LEN
    &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && p.dcid == dcid
}

/// A connection that `accept` made is of a datagram with an Initial that opens.
pub proof fn lemma_accepted_opened(
    d: Seq<u8>,
    now: u64,
    r: quictls::api_spec::qs_view::SpecRand,
    tp: quic::tp::TransportParams,
    q: quictls::api_spec::qs_view::SpecQuicServer,
    ev: Seq<quic::h3s_event::AppEvent>,
)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
    ensures
        opened_initial(d),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: quictls::api_spec::qs_view::SpecQuicServer, s2: quictls::api_spec::qs_view::SpecQuicServer|
        #[trigger] accept_mid_kp(d, 0, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(k == accept_keys(d));
    lemma_accept_opened(d, 0, now, r.conn, tp, k, c);
}

/// What a slot that takes an address did on the datagram: its connection was open, and processed a packet of it or left Open
/// on it.
pub open spec fn taken_on_packet(old: SpecSlot, new: SpecSlot) -> bool {
    &&& old.q.v_conn_spec().v_phase_spec() is Open
    &&& new.q.v_conn_spec().v_phase_spec() is Open ==> new.q.h3s.conn.rx_log.len() > old.q.h3s.conn.rx_log.len()
}

/// One unit grows nothing without a packet that opened.
pub open spec fn gated(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    // a connection begins with an Initial that opens, admitted, and holds that one address
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> (u matches Unit::Datagram { d, from, now, .. }
        && !old.stop && handshakes(old).len() < RETRY_THRESHOLD && route_spec(old.route, d) == SpecRoute::NewInitial
        && initial_adm(old, d, from, now) is New && opened_initial(d) && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, from))
    // an address is added to one only for the datagram's packets
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && old.slots.contains_key(c) && new.slots[c].addrs != old.slots[c].addrs
        ==> (u matches Unit::Datagram { from, .. } && taken_on_packet(old.slots[c], new.slots[c]) && exists|p: PathId|
        !old.slots[c].addrs.contains_key(p) && new.slots[c].addrs == #[trigger] old.slots[c].addrs.insert(p, from))
    // no datagram moves the route table
    &&& new.route != old.route ==> u is Slot
}

/// The connections' recovery is there (every view of a run: `lemma_rs_there`).
pub open spec fn rs_there(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> s.slots[c].q.h3s.conn.rs is Some
}

proof fn lemma_delivered_gated(old: SpecSlot, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecSlot)
    requires
        slot_on_paths(old),
        old.q.h3s.conn.rs is Some,
        exists|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
            path_of(old, from, path, new) && #[trigger] receive_step(old.q, d, path, now, rnd, new.q, ev),
        new.addrs != old.addrs,
    ensures
        taken_on_packet(old, new),
        exists|p: PathId| !old.addrs.contains_key(p) && new.addrs == #[trigger] old.addrs.insert(p, from),
{
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old, from, path, new) && #[trigger] receive_step(old.q, d, path, now, rnd, new.q, ev);
    let (a, b) = (old.q.v_conn_spec(), new.q.v_conn_spec());
    assert(new.addrs == old.addrs.insert(path, from) && conn_paths(b).contains(path));
    assert(!old.addrs.contains_key(path)) by {
        if old.addrs.contains_key(path) {
            assert(old.addrs[path] == from);
            assert(old.addrs.insert(path, from) =~= old.addrs);
        }
    }
    lemma_conn_paths(a);
    lemma_conn_paths(b);
    lemma_qsg_paths(old.q, new.q, path);
    assert(old.addrs.dom().contains(path) == conn_paths(a).contains(path));
    assert(b.paths.paths.has(path) && !a.paths.paths.has(path));
    lemma_feds_receive(old.q, d, path, now, rnd, new.q, ev);
    assert(taken_on_packet(old, new)) by {
        reveal(conn_fed);
    }
}

/// C10: each unit of the server's is `gated`.
pub proof fn theorem_tables_gated(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        slots_on_paths(old),
        rs_there(old),
    ensures
        gated(old, u, new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            match route_spec(old.route, d) {
                SpecRoute::Existing(c) => {
                    if new.slots != old.slots && delivered(old, c, d, from, now, rnd, new) && new.slots[c].addrs != old.slots[c].addrs {
                        assert(slot_on_paths(old.slots[c])) by {
                            reveal(slots_on_paths);
                        }
                        lemma_delivered_gated(old.slots[c], d, from, now, rnd, new.slots[c]);
                    }
                },
                SpecRoute::NewInitial => {
                    if exists|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) {
                        assert(accepted(old, d, from, now, rnd, new));
                        let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<quic::h3s_event::AppEvent>|
                            new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                                && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, from) && units_frame(old, new, Some(c));
                        lemma_accepted_opened(d, now, rand_keyed(rnd, old.cfg.reset_key), tp, new.slots[c].q, ev);
                    }
                },
                _ => {},
            }
        },
        _ => {},
    }
}

/// C10 over a whole run: every step of every run of the server's is `gated`.
pub proof fn theorem_every_step_gated(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        forall|k: int| 0 <= k < units.len() ==> gated(run[k], #[trigger] units[k], run[k + 1]),
{
    hide(server_ok_run);
    hide(gated);
    assert forall|k: int| 0 <= k < units.len() implies gated(run[k], #[trigger] units[k], run[k + 1]) by {
        lemma_step_gated(h, cfg, run, units, k);
    }
}

proof fn lemma_step_gated(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        gated(run[k], units[k], run[k + 1]),
{
    lemma_rs_there(h, cfg, run, units, k);
    assert(run[k + 1].hist.take(run[k].hist.len() as int) == run[k].hist);
    lemma_slots_on_paths(h, cfg, run, units, k);
    theorem_tables_gated(run[k], units[k], run[k + 1]);
}

proof fn lemma_rs_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        rs_there(run[k]),
{
    hide(server_ok_run);
    lemma_view_in(h, cfg, run, units, k);
    assert forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) implies run[k].slots[c].q.h3s.conn.rs is Some by {
        assert(led_of(run, units, k).0.who.dom() == run[k].slots.dom());
        lemma_has_rs(h, cfg, run, units, k, c);
    }
}

} // verus!
