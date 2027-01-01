//! `QsNeeds` at the shipped `QuicServerG` (CUTOVER): each item is one call into quictls's proof of it. N7 (rulings
//! COORD-R3, COORD-R3b): `lemma_qsg_paths`, of the connection's paths and the stash's (`api_spec/qs_view.rs`).
//! N9: `quictls::api::lemma_issues`. N11 (ruling COORD-R5): `cid_routed`/`cid_clean` are quictls's `qs_routed`/
//! `qs_clean` (the connection's `routed_g` and `dirty_g`, quic::conn::cid_route), `quictls::api::lemma_routed`. N12: `quictls::api::lemma_issued_routed`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{part_step, initial_od, shell_moved, shell_sent};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::needs::{issues_from, part_ranges, qlog, rand_ranges};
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
use super::needs::QsNeeds;
#[allow(unused_imports)]
use quictls::qsg::paths::*;
use h3::conn::H3Conn;
use quic::conn::Connection;
use quic::h3s_glue::H3ServerG;
use quictls::qsg::QuicServerG;
use tls::recorded::TlsServer;

verus! {

/// The shipped connection: the generic glue at the real connection, TLS, HTTP/3 and h3-over-QUIC implementations.
pub type Shipped<'a> = QuicServerG<'a, Connection, TlsServer<'a>, H3Conn, H3ServerG<Connection, H3Conn>>;

/// The shipped units (`os`'s binary runs `Server<'a, ShippedUnits<'a>>`).
pub type ShippedUnits<'a> = super::ShellUnits<'a, Shipped<'a>>;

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
proof fn lemma_qsg_paths_moved(old: SpecQuicServer, new: SpecQuicServer)
    requires
        shell_moved(old, new),
    ensures
        qs_paths_same(old, new),
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(old, new, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(old, new, out);
        lemma_paths_shell(old, new, out, 0, arbitrary(), Seq::empty(), false, Seq::empty(), Ok(()), Ok(0));
    } else if quictls::api::qs_retire_step(old, new) || quictls::api::qs_count_step(old, new) {
        lemma_paths_shell(old, new, Seq::empty(), 0, arbitrary(), Seq::empty(), false, Seq::empty(), Ok(()), Ok(0));
    } else if exists|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>,
        r: Result<(), quic::h3_server_api::SendError>| #[trigger] respond_step(old, id, resp, fin, new, ev, r) {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>,
            r: Result<(), quic::h3_server_api::SendError>| #[trigger] respond_step(old, id, resp, fin, new, ev, r);
        lemma_paths_shell(old, new, Seq::empty(), id, resp, Seq::empty(), fin, ev, r, Ok(0));
    }
}

/// N9 at `QuicServerG`: `QsNeeds::lemma_issues`'s ensures, by quictls's proof (`quictls::cids::lemma_issues`).
pub proof fn lemma_qsg_issues(
    old: SpecQuicServer,
    new: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    tp: quic::tp::TransportParams,
    p: Option<PathId>,
    o: Seq<u8>,
)
    ensures
        receive_step(old, d, path, now, r, new, ev) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
        receive_step(old, d, path, now, r, new, ev) && quictls::cids::rand_own(old, r) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        timeout_step(old, now, rand, new, ev) ==> issues_from(qlog(old), qlog(new), part_ranges(rand)),
        timeout_step(old, now, rand, new, ev) && quictls::drawn::draws_of(new) == quictls::drawn::draws_of(old) ==> issues_from(
            qlog(old),
            qlog(new),
            Seq::empty(),
        ),
        pump_step(old, now, r, new, ev, prog) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
        quictls::api::qs_reset_step(old, d, now, new, ev) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        transmit_step(old, now, new, p, o) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        shell_sent(old, new) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        accepted_ok(d, path, now, r, tp, Some(new), ev) ==> initial_od(d) is Some && issues_from(
            Seq::empty(),
            qlog(new),
            rand_ranges(r).push(initial_od(d)->Some_0),
        ) && exists|i: int|
            0 <= i < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add && qlog(new)[i]->Add_0@ == initial_od(
                d,
            )->Some_0,
{
    quictls::api::lemma_issues(old, new, d, path, now, r, rand, ev, prog, tp, p, o);
    if timeout_step(old, now, rand, new, ev) && quictls::drawn::draws_of(new) == quictls::drawn::draws_of(old) {
        quictls::cids::lemma_issues_held(old, now, rand, new, ev);
    }
    if receive_step(old, d, path, now, r, new, ev) && quictls::cids::rand_own(old, r) {
        quictls::cids::lemma_receive_own(old, d, path, now, r, new, ev);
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

impl<'a> QsNeeds<'a> for Shipped<'a> {
    proof fn lemma_part(old: SpecQuicServer, new: SpecQuicServer, end: bool, now: u64) {
        if part_step(old, end, now, new) {
            lemma_qsg_part(old, new, end, now);
        }
    }

    proof fn lemma_issues(
        old: SpecQuicServer,
        new: SpecQuicServer,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        tp: quic::tp::TransportParams,
        p: Option<PathId>,
        o: Seq<u8>,
    ) {
        lemma_qsg_issues(old, new, d, path, now, r, rand, ev, prog, tp, p, o);
    }

    open spec fn cid_routed(v: SpecQuicServer) -> Set<Seq<u8>> {
        quictls::api::qs_routed(v)
    }

    open spec fn cid_clean(v: SpecQuicServer) -> bool {
        quictls::api::qs_clean(v)
    }

    proof fn lemma_routed(
        old: SpecQuicServer,
        new: SpecQuicServer,
        out: Seq<quic::route::CidUpdate>,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        tp: quic::tp::TransportParams,
        p: Option<PathId>,
        o: Seq<u8>,
    ) {
        quictls::api::lemma_routed(old, new, out, d, path, now, r, rand, ev, prog, tp, p, o);
    }

    proof fn lemma_polled_rests(old: SpecQuicServer, new: SpecQuicServer, out: Seq<quic::route::CidUpdate>) {
        assert forall|x: Seq<u8>| #[trigger] Self::cid_routed(new).contains(x) implies quictls::drawn::own_id(new, x) by {
            quictls::drawn::lemma_polled_own(old, new, out, x);
        }
    }

    proof fn lemma_routes_grew(a: SpecQuicServer, z: SpecQuicServer, key: Seq<u8>) {
        quictls::api::lemma_routes_grew(a, z, key);
    }

    proof fn lemma_issued_routed(v: SpecQuicServer, key: Seq<u8>, x: Seq<u8>) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(v.h3s.conn);
        let c = v.v_conn_spec().cids;
        assert forall|j: int| 0 <= j < c.cid_updates.len() && (#[trigger] c.cid_updates[j]) is Add implies !quic::conn::route_fold(
            c.routed_g,
            c.cid_updates.take(j),
        ).contains(c.cid_updates[j]->Add_0@) by {
            assert(qlog(v)[j] is Add);
        }
        quic::conn::lemma_fresh_intro(c.routed_g, c.cid_updates);
        assert(c.issued_g == c.local_cids.issued());
        if quictls::drawn::first_held(v, x) {
            quictls::drawn::lemma_first_held(v, x);
        }
        quictls::api::lemma_issued_routed(v, key, x);
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<Option<super::state::SlotG<Shipped<'static>>>>() <= super::state::SLOT_BYTES);
