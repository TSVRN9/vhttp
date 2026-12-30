//! `gone_tls_lone`: a datagram whose packet is not 1-RTT fed TLS nothing before it. A module of its own, for the rlimit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::{rtt_base, rtt_init};
use tls::config::SpecCertChain;
use quic::api_spec::conn_vocab::unfold::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::api_spec::qs_acts::got_pkts;
use crate::slept::lemma_went_on;
use crate::h3_told::is_said;
use crate::gone_first::{lemma_from_home, lemma_unit_rec};
use crate::gone_lone::{lone_before, only_got};
use quic::api_spec::conn_api::SpecPathRtt;
use quictls::api_spec::qs_view::SpecRand;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use tls::flight::SpecTlsEvent;
use crate::gone_tls::*;
use crate::gone_tls::mild;
use crate::gone_tls::*;
use crate::gone_tls_lone::*;

verus! {

/// The datagram of a packet which is not 1-RTT fed TLS nothing before it (RFC 9001 §5.7: TLS is fed once the packets are through).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_no_fed(run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, n: int, k: int)
    requires
        unit_ok(run[m], units[m], run[m + 1]),
        units[m] is Datagram || units[m] is Pump,
        hears(run[m], units[m], run[m + 1], c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !quictls::qsg::cuts::app_from(run[m + 1].slots[c].q.log, n),
        n == run[m].slots[c].q.log.len(),
        n <= k,
        k < run[m + 1].slots[c].q.log.len(),
        run[m + 1].slots[c].q.log[k] is Got,
        !(run[m + 1].slots[c].q.log[k]->Got_p.kind is OneRtt),
    ensures
        unfed_till(run[m + 1].slots[c].q.log, n, k),
{
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    lemma_lone_unit(old, u, new, c);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(run[m].slots[c], from, path, run[m + 1].slots[c]) && #[trigger] receive_step(run[m].slots[c].q, d, path, now, rnd, run[m + 1].slots[c].q, ev);
    quictls::qsg::cuts::lemma_receive_behind(run[m].slots[c].q, d, path, now, rnd, run[m + 1].slots[c].q, ev);
    reveal(unfed_till);
}

} // verus!
