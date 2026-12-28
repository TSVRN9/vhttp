//! The constants, specs and small lemmas of shell's `units_g::qsg_needs` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{part_step, initial_od, shell_moved, shell_sent};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units_g::needs::{issues_from, qlog};
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_view::{qs_paths, qs_paths_same, stash_on_path};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_paths::{conn_paths, conn_paths_within};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[allow(unused_imports)]
use quictls::qsg::paths::*;
use h3::conn::H3Conn;
use quic::conn::Connection;
use quic::h3s_glue::H3ServerG;
use quictls::qsg::QuicServerG;
use tls::recorded::TlsServer;

verus! {

/// N7: the paths over each relation the shell drives. `accept` holds its path only; `receive` adds at most its path and
/// loses none, and what is kept for 1-RTT (D13) still came on a path held; `transmit` sends on a held path; every other keeps
/// them (`qs_paths_same`), the backlog's step when what is kept came on a path held.
pub proof fn lemma_qsg_paths(old: SpecQuicServer, new: SpecQuicServer, path: PathId)
    ensures
        (exists|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
            #[trigger] accepted_ok(d, path, now, r, tp, Some(new), ev)) ==> conn_paths(new.v_conn_spec()) == set![path]
            && stash_on_path(new),
        (exists|d: Seq<u8>, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(
            old,
            d,
            path,
            now,
            r,
            new,
            ev,
        )) ==> conn_paths_within(old.v_conn_spec(), new.v_conn_spec(), path) && (stash_on_path(old) ==> stash_on_path(new)),
        (exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, Some(path), out)) ==> qs_paths(
            old,
        ).contains(path) && qs_paths_same(old, new),
        (exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, None, out)) ==> qs_paths_same(old, new),
        (exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev))
            ==> qs_paths_same(old, new),
        (exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(
            old,
            now,
            r,
            new,
            ev,
            p,
        )) && stash_on_path(old) ==> qs_paths_same(old, new),
        (exists|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old, tail, now, new, ev))
            ==> qs_paths_same(old, new),
        shell_moved(old, new) ==> qs_paths_same(old, new),
{
    if exists|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        #[trigger] accepted_ok(d, path, now, r, tp, Some(new), ev) {
        let (d, now, r, tp, ev) = choose|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams,
            ev: Seq<AppEvent>| #[trigger] accepted_ok(d, path, now, r, tp, Some(new), ev);
        lemma_paths_accept(d, path, now, r, tp, new, ev);
    }
    if exists|d: Seq<u8>, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r,
        new, ev) {
        let (d, now, r, ev) = choose|d: Seq<u8>, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(
            old, d, path, now, r, new, ev);
        lemma_paths_receive(old, d, path, now, r, new, ev);
    }
    if exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, Some(path), out) {
        let (now, out) = choose|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, Some(path), out);
        lemma_paths_transmit(old, now, new, Some(path), out);
    }
    if exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, None, out) {
        let (now, out) = choose|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, None, out);
        lemma_paths_transmit(old, now, new, None, out);
    }
    if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now,
            rand, new, ev);
        lemma_paths_timeout(old, now, rand, new, ev);
    }
    if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new,
        ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_paths_pump(old, now, r, new, ev, p);
    }
    if exists|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old, tail, now,
        new, ev) {
        let (tail, now, ev) = choose|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            quictls::api::qs_reset_step(old, tail, now, new, ev);
        lemma_paths_reset(old, tail, now, new, ev);
    }
    if shell_moved(old, new) {
        lemma_qsg_paths_moved(old, new);
    }
}

/// `shell_moved`'s three relations keep the paths.
pub proof fn lemma_qsg_paths_moved(old: SpecQuicServer, new: SpecQuicServer)
    requires
        shell_moved(old, new),
    ensures
        qs_paths_same(old, new),
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(old, new, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(old, new, out);
        lemma_paths_shell(old, new, out, 0, arbitrary(), Seq::empty(), false, Seq::empty(), Ok(()), Ok(0));
    } else if quictls::api::qs_retire_step(old, new) {
        lemma_paths_shell(old, new, Seq::empty(), 0, arbitrary(), Seq::empty(), false, Seq::empty(), Ok(()), Ok(0));
    } else if exists|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>,
        r: Result<(), quic::h3_server_api::SendError>| #[trigger] respond_step(old, id, resp, fin, new, ev, r) {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>,
            r: Result<(), quic::h3_server_api::SendError>| #[trigger] respond_step(old, id, resp, fin, new, ev, r);
        lemma_paths_shell(old, new, Seq::empty(), id, resp, Seq::empty(), fin, ev, r, Ok(0));
    }
}

/// `QsNeeds::lemma_part` at `QuicServerG`, by quictls's lemmas.
pub proof fn lemma_qsg_part(old: SpecQuicServer, new: SpecQuicServer, end: bool, now: u64)
    requires
        part_step(old, end, now, new),
    ensures
        qs_paths_same(old, new),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        quictls::api::qs_routed(new) == quictls::api::qs_routed(old),
        quictls::api::qs_clean(new) == quictls::api::qs_clean(old),
{
    let ev = arbitrary::<Seq<AppEvent>>();
    quictls::api::lemma_issues(old, new, arbitrary(), arbitrary(), now, arbitrary(), arbitrary(), ev, arbitrary(), arbitrary(),
        arbitrary(), arbitrary());
    quictls::api::lemma_routed(old, new, arbitrary(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(), ev, arbitrary(),
        arbitrary(), arbitrary(), arbitrary());
    lemma_paths_shell(old, new, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), ev, arbitrary(),
        arbitrary());
}

} // verus!
